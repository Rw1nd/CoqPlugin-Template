(* Source: extracted_lemmas-gpt/compcert/compcert_52_backend_RTL.v
   Target lemma: step_exec_Inop_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b62fa3abf74e.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Linking Integers Values Builtins Events Memory Globalenvs Smallstep.

From compcert Require Import Op Registers.

Definition node := positive.

Definition regset := Regmap.t val.

Inductive instruction : Type :=
  | Inop : node -> instruction
  | Iop : operation -> list reg -> reg -> node -> instruction
  | Iload :
      memory_chunk -> addressing -> list reg -> reg -> node -> instruction
  | Istore :
      memory_chunk -> addressing -> list reg -> reg -> node -> instruction
  | Icall :
      signature -> reg + ident -> list reg -> reg -> node -> instruction
  | Itailcall : signature -> reg + ident -> list reg -> instruction
  | Ibuiltin :
      external_function ->
      list (builtin_arg reg) -> builtin_res reg -> node -> instruction
  | Icond : condition -> list reg -> node -> node -> instruction
  | Ijumptable : reg -> list node -> instruction
  | Ireturn : option reg -> instruction.

Definition code : Type := PTree.t instruction.

Record function : Type :=
  mkfunction {
      fn_sig : signature;
      fn_params : list reg;
      fn_stacksize : Z;
      fn_code : code;
      fn_entrypoint : node
    }.

Definition fundef := AST.fundef function.

Definition genv := Genv.t fundef unit.

Definition program := AST.program fundef unit.

Definition funsig (fd : fundef) :=
  match fd with
  | Internal f => fn_sig f
  | External ef => ef_sig ef
  end.

Definition instr_uses (i : instruction) : list reg :=
  match i with
  | Inop s => nil
  | Iop op args res s => args
  | Iload chunk addr args dst s => args
  | Istore chunk addr args src s => src :: args
  | Icall sig (inl r) args res s => r :: args
  | Icall sig (inr id) args res s => args
  | Itailcall sig (inl r) args => r :: args
  | Itailcall sig (inr id) args => args
  | Ibuiltin ef args res s => params_of_builtin_args args
  | Icond cond args ifso ifnot => args
  | Ijumptable arg tbl => arg :: nil
  | Ireturn None => nil
  | Ireturn (Some arg) => arg :: nil
  end.

Definition instr_defs (i : instruction) : option reg :=
  match i with
  | Inop s => None
  | Iop op args res s => Some res
  | Iload chunk addr args dst s => Some dst
  | Istore chunk addr args src s => None
  | Icall sig ros args res s => Some res
  | Itailcall sig ros args => None
  | Ibuiltin ef args res s =>
      match res with
      | BR r => Some r
      | _ => None
      end
  | Icond cond args ifso ifnot => None
  | Ijumptable arg tbl => None
  | Ireturn optarg => None
  end.

Fixpoint init_regs (vl : list val) (rl : list reg) {struct rl} : regset :=
  match rl, vl with
  | r1 :: rs, v1 :: vs => Regmap.set r1 v1 (init_regs vs rs)
  | _, _ => Regmap.init Vundef
  end.

Inductive stackframe : Type :=
  | Stackframe :
      forall (res : reg) (f : function) (sp : val) (pc : node) (rs : regset),
      stackframe.

Inductive state : Type :=
  | State :
      forall (stack : list stackframe) (f : function)
        (sp : val) (pc : node) (rs : regset) (m : mem),
      state
  | Callstate :
      forall (stack : list stackframe) (f : fundef)
        (args : list val) (m : mem),
      state
  | Returnstate :
      forall (stack : list stackframe) (v : val) (m : mem),
      state.

Definition find_function (ge : genv) (ros : reg + ident) (rs : regset) :
  option fundef :=
  match ros with
  | inl r => Genv.find_funct ge (rs # r)
  | inr symb =>
      match Genv.find_symbol ge symb with
      | None => None
      | Some b => Genv.find_funct_ptr ge b
      end
  end.

Inductive final_state : state -> int -> Prop :=
  | final_state_intro :
      forall r m, final_state (Returnstate nil (Vint r) m) r.

Definition max_pc_function (f : function) :=
  PTree.fold (fun m pc i => Pos.max m pc) f.(fn_code) 1%positive.

Inductive initial_state (p : program) : state -> Prop :=
  | initial_state_intro :
      forall b f m0,
      Genv.init_mem p = Some m0 ->
      Genv.find_symbol (Genv.globalenv p) p.(prog_main) = Some b ->
      Genv.find_funct_ptr (Genv.globalenv p) b = Some f ->
      funsig f = signature_main ->
      initial_state p (Callstate nil f nil m0).

Inductive step (ge : genv) : state -> trace -> state -> Prop :=
  | exec_Inop :
      forall s f sp pc rs m pc',
      (fn_code f) ! pc = Some (Inop pc') ->
      step ge (State s f sp pc rs m) E0 (State s f sp pc' rs m)
  | exec_Iop :
      forall s f sp pc rs m op args res pc' v,
      (fn_code f) ! pc = Some (Iop op args res pc') ->
      eval_operation ge sp op (rs ## args) m = Some v ->
      step ge (State s f sp pc rs m) E0
        (State s f sp pc' (rs # res <- v) m)
  | exec_Iload :
      forall s f sp pc rs m chunk addr args dst pc' a v,
      (fn_code f) ! pc = Some (Iload chunk addr args dst pc') ->
      eval_addressing ge sp addr (rs ## args) = Some a ->
      Mem.loadv chunk m a = Some v ->
      step ge (State s f sp pc rs m) E0
        (State s f sp pc' (rs # dst <- v) m)
  | exec_Istore :
      forall s f sp pc rs m chunk addr args src pc' a m',
      (fn_code f) ! pc = Some (Istore chunk addr args src pc') ->
      eval_addressing ge sp addr (rs ## args) = Some a ->
      Mem.storev chunk m a (rs # src) = Some m' ->
      step ge (State s f sp pc rs m) E0 (State s f sp pc' rs m')
  | exec_Icall :
      forall s f sp pc rs m sig ros args res pc' fd,
      (fn_code f) ! pc = Some (Icall sig ros args res pc') ->
      find_function ge ros rs = Some fd ->
      funsig fd = sig ->
      step ge (State s f sp pc rs m) E0
        (Callstate (Stackframe res f sp pc' rs :: s) fd (rs ## args) m)
  | exec_Itailcall :
      forall s f stk pc rs m sig ros args fd m',
      (fn_code f) ! pc = Some (Itailcall sig ros args) ->
      find_function ge ros rs = Some fd ->
      funsig fd = sig ->
      Mem.free m stk 0 f.(fn_stacksize) = Some m' ->
      step ge (State s f (Vptr stk Ptrofs.zero) pc rs m) E0
        (Callstate s fd (rs ## args) m')
  | exec_Ibuiltin :
      forall s f sp pc rs m ef args res pc' vargs t vres m',
      (fn_code f) ! pc = Some (Ibuiltin ef args res pc') ->
      eval_builtin_args ge (fun r => rs # r) sp m args vargs ->
      external_call ef ge vargs m t vres m' ->
      step ge (State s f sp pc rs m) t
        (State s f sp pc' (regmap_setres res vres rs) m')
  | exec_Icond :
      forall s f sp pc rs m cond args ifso ifnot b pc',
      (fn_code f) ! pc = Some (Icond cond args ifso ifnot) ->
      eval_condition cond (rs ## args) m = Some b ->
      pc' = (if b then ifso else ifnot) ->
      step ge (State s f sp pc rs m) E0 (State s f sp pc' rs m)
  | exec_Ijumptable :
      forall s f sp pc rs m arg tbl n pc',
      (fn_code f) ! pc = Some (Ijumptable arg tbl) ->
      rs # arg = Vint n ->
      list_nth_z tbl (Int.unsigned n) = Some pc' ->
      step ge (State s f sp pc rs m) E0 (State s f sp pc' rs m)
  | exec_Ireturn :
      forall s f stk pc rs m optarg m',
      (fn_code f) ! pc = Some (Ireturn optarg) ->
      Mem.free m stk 0 f.(fn_stacksize) = Some m' ->
      step ge (State s f (Vptr stk Ptrofs.zero) pc rs m) E0
        (Returnstate s (regmap_optget optarg Vundef rs) m')
  | exec_function_internal :
      forall s f args m m' stk,
      Val.has_argtype_list args (fn_sig f).(sig_args) ->
      Mem.alloc m 0 f.(fn_stacksize) = (m', stk) ->
      step ge (Callstate s (Internal f) args m) E0
        (State s f (Vptr stk Ptrofs.zero) (fn_entrypoint f)
           (init_regs args (fn_params f)) m')
  | exec_function_external :
      forall s ef args res t m m',
      external_call ef ge args m t res m' ->
      step ge (Callstate s (External ef) args m) t (Returnstate s res m')
  | exec_return :
      forall res f sp pc rs s vres m,
      step ge (Returnstate (Stackframe res f sp pc rs :: s) vres m) E0
        (State s f sp pc (rs # res <- vres) m).

Definition max_reg_instr (m : positive) (pc : node) (i : instruction) :=
  match i with
  | Inop s => m
  | Iop op args res s => fold_left Pos.max args (Pos.max res m)
  | Iload chunk addr args dst s => fold_left Pos.max args (Pos.max dst m)
  | Istore chunk addr args src s => fold_left Pos.max args (Pos.max src m)
  | Icall sig (inl r) args res s =>
      fold_left Pos.max args (Pos.max r (Pos.max res m))
  | Icall sig (inr id) args res s =>
      fold_left Pos.max args (Pos.max res m)
  | Itailcall sig (inl r) args =>
      fold_left Pos.max args (Pos.max r m)
  | Itailcall sig (inr id) args =>
      fold_left Pos.max args m
  | Ibuiltin ef args res s =>
      fold_left Pos.max (params_of_builtin_args args)
        (fold_left Pos.max (params_of_builtin_res res) m)
  | Icond cond args ifso ifnot =>
      fold_left Pos.max args m
  | Ijumptable arg tbl =>
      Pos.max arg m
  | Ireturn None =>
      m
  | Ireturn (Some arg) =>
      Pos.max arg m
  end.

Parameter transf : node -> instruction -> instruction.

Definition transf_function (f : function) : function :=
  mkfunction f.(fn_sig) f.(fn_params) f.(fn_stacksize)
    (PTree.map transf f.(fn_code)) f.(fn_entrypoint).

Definition successors_instr (i : instruction) : list node :=
  match i with
  | Inop s => s :: nil
  | Iop op args res s => s :: nil
  | Iload chunk addr args dst s => s :: nil
  | Istore chunk addr args src s => s :: nil
  | Icall sig ros args res s => s :: nil
  | Itailcall sig ros args => nil
  | Ibuiltin ef args res s => s :: nil
  | Icond cond args ifso ifnot => ifso :: ifnot :: nil
  | Ijumptable arg tbl => tbl
  | Ireturn optarg => nil
  end.

Definition successors_map (f : function) : PTree.t (list node) :=
  PTree.map1 successors_instr f.(fn_code).

Definition defmap := PTree.t (globdef fundef unit).

Definition is_known_runtime_function (dm : defmap)
  (ros : reg + ident) : option builtin_function :=
  match ros with
  | inl r => None
  | inr id =>
      match dm ! id with
      | Some (Gfun (External (EF_runtime name sg))) =>
          lookup_builtin_function name sg
      | _ => None
      end
  end.

Definition max_reg_function (f : function) :=
  Pos.max (PTree.fold max_reg_instr f.(fn_code) 1%positive)
    (fold_left Pos.max f.(fn_params) 1%positive).

Definition semantics (p : program) :=
  Semantics step (initial_state p) final_state (Genv.globalenv p).


(* Extracted target lemma. *)
Lemma step_exec_Inop_inv :
  forall ge s f sp pc rs m t st pc',
    (fn_code f) ! pc = Some (Inop pc') ->
    step ge (State s f sp pc rs m) t st ->
    t = E0 /\ st = State s f sp pc' rs m.
Proof.
  intros ge s f sp pc rs m t st pc' Hcode Hstep.
  inversion Hstep; subst; try congruence.
  split.
  - reflexivity.
  - (* Align the `pc'` from the premise with the one produced by inversion. *)
    rewrite Hcode in H7.
    inversion H7; subst; reflexivity.
Qed.

End CoqLoad_b62fa3abf74e.
