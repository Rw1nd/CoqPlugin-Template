(* Source: extracted_lemmas-gpt/compcert/compcert_8_backend_Mach.v
   Target lemma: mach_find_label_some_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8bc39f97713b.
From compcert Require Import Coqlib.

From compcert Require Import Maps.

From compcert Require Import AST.

From compcert Require Import Integers.

From compcert Require Import Values.

From compcert Require Import Memory.

From compcert Require Import Globalenvs.

From compcert Require Import Events.

From compcert Require Import Smallstep.

From compcert Require Import Op.

From compcert Require Import Locations.

From compcert Require Import Conventions.

From compcert Require Stacklayout.

Definition label := positive.

Inductive instruction : Type :=
  | Mgetstack : ptrofs -> typ -> mreg -> instruction
  | Msetstack : mreg -> ptrofs -> typ -> instruction
  | Mgetparam : ptrofs -> typ -> mreg -> instruction
  | Mop : operation -> list mreg -> mreg -> instruction
  | Mload : memory_chunk -> addressing -> list mreg -> mreg -> instruction
  | Mstore : memory_chunk -> addressing -> list mreg -> mreg -> instruction
  | Mcall : signature -> mreg + ident -> instruction
  | Mtailcall : signature -> mreg + ident -> instruction
  | Mbuiltin :
      external_function ->
      list (builtin_arg mreg) -> builtin_res mreg -> instruction
  | Mlabel : label -> instruction
  | Mgoto : label -> instruction
  | Mcond : condition -> list mreg -> label -> instruction
  | Mjumptable : mreg -> list label -> instruction
  | Mreturn : instruction.

Definition code := list instruction.

Record function : Type :=
  mkfunction {
    fn_sig : signature;
    fn_code : code;
    fn_stacksize : Z;
    fn_link_ofs : ptrofs;
    fn_retaddr_ofs : ptrofs
  }.

Definition fundef := AST.fundef function.

Definition program := AST.program fundef unit.

Definition genv := Genv.t fundef unit.

Definition regset := mreg -> val.

Definition regset_init (v : val) : regset :=
  fun _ => v.

Definition regset_set (r : mreg) (v : val) (rs : regset) : regset :=
  fun r' =>
    match mreg_eq r' r with
    | left _ => v
    | right _ => rs r'
    end.

Definition load_stack (m : mem) (sp : val) (ty : typ) (ofs : ptrofs) :=
  Mem.loadv (chunk_of_type ty) m (Val.offset_ptr sp ofs).

Definition store_stack (m : mem) (sp : val) (ty : typ) (ofs : ptrofs) (v : val) :=
  Mem.storev (chunk_of_type ty) m (Val.offset_ptr sp ofs) v.

Inductive stackframe : Type :=
  Stackframe :
    forall (f : block) (sp : val) (retaddr : val) (c : code), stackframe.

Definition parent_sp (s : list stackframe) : val :=
  match s with
  | nil => Vnullptr
  | Stackframe f sp ra c :: s' => sp
  end.

Definition parent_ra (s : list stackframe) : val :=
  match s with
  | nil => Vnullptr
  | Stackframe f sp ra c :: s' => ra
  end.

Inductive state : Type :=
  | State :
      forall (stack : list stackframe) (f : block)
             (sp : val) (c : code) (rs : regset) (m : mem),
      state
  | Callstate :
      forall (stack : list stackframe) (f : block) (rs : regset) (m : mem),
      state
  | Returnstate :
      forall (stack : list stackframe) (rs : regset) (m : mem), state.

Definition is_label (lbl : label) (instr : instruction) : bool :=
  match instr with
  | Mlabel lbl' => if peq lbl lbl' then true else false
  | _ => false
  end.

Fixpoint find_label (lbl : label) (c : code) {struct c} : option code :=
  match c with
  | nil => None
  | i1 :: il => if is_label lbl i1 then Some il else find_label lbl il
  end.

Inductive extcall_arg (rs : regset) (m : mem) (sp : val) : loc -> val -> Prop :=
  | extcall_arg_reg :
      forall r,
      extcall_arg rs m sp (R r) (rs r)
  | extcall_arg_stack :
      forall ofs ty v,
      load_stack m sp ty
        (Ptrofs.repr (Stacklayout.fe_ofs_arg + 4 * ofs)) = Some v ->
      extcall_arg rs m sp (S Outgoing ofs ty) v.

Inductive extcall_arg_pair (rs : regset) (m : mem) (sp : val) :
  rpair loc -> val -> Prop :=
  | extcall_arg_one :
      forall l v,
      extcall_arg rs m sp l v ->
      extcall_arg_pair rs m sp (One l) v
  | extcall_arg_twolong :
      forall hi lo vhi vlo,
      extcall_arg rs m sp hi vhi ->
      extcall_arg rs m sp lo vlo ->
      extcall_arg_pair rs m sp (Twolong hi lo) (Val.longofwords vhi vlo).

Definition extcall_arguments (rs : regset) (m : mem) (sp : val)
  (sg : signature) (args : list val) : Prop :=
  list_forall2 (extcall_arg_pair rs m sp) (loc_arguments sg) args.

Fixpoint undef_regs (rl : list mreg) (rs : regset) {struct rl} : regset :=
  match rl with
  | nil => rs
  | r1 :: rl' => regset_set r1 Vundef (undef_regs rl' rs)
  end.

Definition undef_caller_save_regs (rs : regset) : regset :=
  fun r => if is_callee_save r then rs r else Vundef.

Fixpoint set_res (res : builtin_res mreg) (v : val) (rs : regset) : regset :=
  match res with
  | BR r => regset_set r v rs
  | BR_none => rs
  | BR_splitlong hi lo =>
      set_res lo (Val.loword v) (set_res hi (Val.hiword v) rs)
  end.

Definition set_pair (p : rpair mreg) (v : val) (rs : regset) : regset :=
  match p with
  | One r => regset_set r v rs
  | Twolong rhi rlo =>
      regset_set rlo (Val.loword v) (regset_set rhi (Val.hiword v) rs)
  end.

Definition is_leaf_function (f : function) : bool :=
  List.forallb
    (fun i =>
       match i with
       | Mcall _ _ => false
       | _ => true
       end) f.(fn_code).

Definition funsig (fd : fundef) :=
  match fd with
  | Internal f => fn_sig f
  | External ef => ef_sig ef
  end.

Definition find_function_ptr (ge : genv) (ros : mreg + ident) (rs : regset) :
  option block :=
  match ros with
  | inl r =>
      match rs r with
      | Vptr b ofs => if Ptrofs.eq ofs Ptrofs.zero then Some b else None
      | _ => None
      end
  | inr symb => Genv.find_symbol ge symb
  end.

Inductive initial_state (p : program) : state -> Prop :=
  initial_state_intro :
    forall fb m0,
    let ge := Genv.globalenv p in
    Genv.init_mem p = Some m0 ->
    Genv.find_symbol ge p.(prog_main) = Some fb ->
    initial_state p (Callstate nil fb (regset_init Vundef) m0).

Inductive final_state : state -> int -> Prop :=
  final_state_intro :
    forall rs m r retcode,
    loc_result signature_main = One r ->
    rs r = Vint retcode ->
    final_state (Returnstate nil rs m) retcode.

Inductive wf_frame (ge : genv) : stackframe -> Prop :=
  wf_stackframe_intro :
    forall fb sp ra c f
      (CODE : Genv.find_funct_ptr ge fb = Some (Internal f))
      (LEAF : is_leaf_function f = false)
      (TAIL : is_tail c f.(fn_code)),
    wf_frame ge (Stackframe fb sp ra c).

Inductive wf_state (ge : genv) : state -> Prop :=
  | wf_normal_state :
      forall s fb sp c rs m f
        (STACK : Forall (wf_frame ge) s)
        (CODE : Genv.find_funct_ptr ge fb = Some (Internal f))
        (TAIL : is_tail c f.(fn_code)),
      wf_state ge (State s fb sp c rs m)
  | wf_call_state :
      forall s fb rs m
        (STACK : Forall (wf_frame ge) s),
      wf_state ge (Callstate s fb rs m)
  | wf_return_state :
      forall s rs m
        (STACK : Forall (wf_frame ge) s),
      wf_state ge (Returnstate s rs m).

Inductive step (ge : genv)
    (return_address_offset : function -> code -> ptrofs -> Prop) :
    state -> trace -> state -> Prop :=
  | exec_Mlabel :
      forall s f sp lbl c rs m,
      step ge return_address_offset
        (State s f sp (Mlabel lbl :: c) rs m) E0
        (State s f sp c rs m)
  | exec_Mgetstack :
      forall s f sp ofs ty dst c rs m v,
      load_stack m sp ty ofs = Some v ->
      step ge return_address_offset
        (State s f sp (Mgetstack ofs ty dst :: c) rs m) E0
        (State s f sp c (regset_set dst v rs) m)
  | exec_Msetstack :
      forall s f sp src ofs ty c rs m m' rs',
      store_stack m sp ty ofs (rs src) = Some m' ->
      rs' = undef_regs (destroyed_by_setstack ty) rs ->
      step ge return_address_offset
        (State s f sp (Msetstack src ofs ty :: c) rs m) E0
        (State s f sp c rs' m')
  | exec_Mgetparam :
      forall s fb f sp ofs ty dst c rs m v rs',
      Genv.find_funct_ptr ge fb = Some (Internal f) ->
      load_stack m sp Tptr f.(fn_link_ofs) = Some (parent_sp s) ->
      load_stack m (parent_sp s) ty ofs = Some v ->
      rs' = regset_set dst v (regset_set temp_for_parent_frame Vundef rs) ->
      step ge return_address_offset
        (State s fb sp (Mgetparam ofs ty dst :: c) rs m) E0
        (State s fb sp c rs' m)
  | exec_Mop :
      forall s f sp op args res c rs m v rs',
      eval_operation ge sp op (List.map rs args) m = Some v ->
      rs' = regset_set res v (undef_regs (destroyed_by_op op) rs) ->
      step ge return_address_offset
        (State s f sp (Mop op args res :: c) rs m) E0
        (State s f sp c rs' m)
  | exec_Mload :
      forall s f sp chunk addr args dst c rs m a v rs',
      eval_addressing ge sp addr (List.map rs args) = Some a ->
      Mem.loadv chunk m a = Some v ->
      rs' = regset_set dst v (undef_regs (destroyed_by_load chunk addr) rs) ->
      step ge return_address_offset
        (State s f sp (Mload chunk addr args dst :: c) rs m) E0
        (State s f sp c rs' m)
  | exec_Mstore :
      forall s f sp chunk addr args src c rs m m' a rs',
      eval_addressing ge sp addr (List.map rs args) = Some a ->
      Mem.storev chunk m a (rs src) = Some m' ->
      rs' = undef_regs (destroyed_by_store chunk addr) rs ->
      step ge return_address_offset
        (State s f sp (Mstore chunk addr args src :: c) rs m) E0
        (State s f sp c rs' m')
  | exec_Mcall :
      forall s fb sp sig ros c rs m f f' ra,
      find_function_ptr ge ros rs = Some f' ->
      Genv.find_funct_ptr ge fb = Some (Internal f) ->
      return_address_offset f c ra ->
      step ge return_address_offset
        (State s fb sp (Mcall sig ros :: c) rs m) E0
        (Callstate (Stackframe fb sp (Vptr fb ra) c :: s) f' rs m)
  | exec_Mtailcall :
      forall s fb stk soff sig ros c rs m f f' m',
      find_function_ptr ge ros rs = Some f' ->
      Genv.find_funct_ptr ge fb = Some (Internal f) ->
      load_stack m (Vptr stk soff) Tptr f.(fn_link_ofs) = Some (parent_sp s) ->
      load_stack m (Vptr stk soff) Tptr f.(fn_retaddr_ofs) =
      Some (parent_ra s) ->
      Mem.free m stk 0 f.(fn_stacksize) = Some m' ->
      step ge return_address_offset
        (State s fb (Vptr stk soff) (Mtailcall sig ros :: c) rs m) E0
        (Callstate s f' rs m')
  | exec_Mbuiltin :
      forall s f sp rs m ef args res c vargs t vres rs' m',
      eval_builtin_args ge rs sp m args vargs ->
      external_call ef ge vargs m t vres m' ->
      rs' = set_res res vres (undef_regs (destroyed_by_builtin ef) rs) ->
      step ge return_address_offset
        (State s f sp (Mbuiltin ef args res :: c) rs m) t
        (State s f sp c rs' m')
  | exec_Mgoto :
      forall s fb f sp lbl c rs m c',
      Genv.find_funct_ptr ge fb = Some (Internal f) ->
      find_label lbl f.(fn_code) = Some c' ->
      step ge return_address_offset
        (State s fb sp (Mgoto lbl :: c) rs m) E0
        (State s fb sp c' rs m)
  | exec_Mcond_true :
      forall s fb f sp cond args lbl c rs m c' rs',
      eval_condition cond (List.map rs args) m = Some true ->
      Genv.find_funct_ptr ge fb = Some (Internal f) ->
      find_label lbl f.(fn_code) = Some c' ->
      rs' = undef_regs (destroyed_by_cond cond) rs ->
      step ge return_address_offset
        (State s fb sp (Mcond cond args lbl :: c) rs m) E0
        (State s fb sp c' rs' m)
  | exec_Mcond_false :
      forall s f sp cond args lbl c rs m rs',
      eval_condition cond (List.map rs args) m = Some false ->
      rs' = undef_regs (destroyed_by_cond cond) rs ->
      step ge return_address_offset
        (State s f sp (Mcond cond args lbl :: c) rs m) E0
        (State s f sp c rs' m)
  | exec_Mjumptable :
      forall s fb f sp arg tbl c rs m n lbl c' rs',
      rs arg = Vint n ->
      list_nth_z tbl (Int.unsigned n) = Some lbl ->
      Genv.find_funct_ptr ge fb = Some (Internal f) ->
      find_label lbl f.(fn_code) = Some c' ->
      rs' = undef_regs destroyed_by_jumptable rs ->
      step ge return_address_offset
        (State s fb sp (Mjumptable arg tbl :: c) rs m) E0
        (State s fb sp c' rs' m)
  | exec_Mreturn :
      forall s fb stk soff c rs m f m',
      Genv.find_funct_ptr ge fb = Some (Internal f) ->
      load_stack m (Vptr stk soff) Tptr f.(fn_link_ofs) = Some (parent_sp s) ->
      load_stack m (Vptr stk soff) Tptr f.(fn_retaddr_ofs) =
      Some (parent_ra s) ->
      Mem.free m stk 0 f.(fn_stacksize) = Some m' ->
      step ge return_address_offset
        (State s fb (Vptr stk soff) (Mreturn :: c) rs m) E0
        (Returnstate s rs m')
  | exec_function_internal :
      forall s fb rs m f m1 m2 m3 stk rs',
      Genv.find_funct_ptr ge fb = Some (Internal f) ->
      Mem.alloc m 0 f.(fn_stacksize) = (m1, stk) ->
      store_stack m1 (Vptr stk Ptrofs.zero) Tptr f.(fn_link_ofs) (parent_sp s) = Some m2 ->
      store_stack m2 (Vptr stk Ptrofs.zero) Tptr f.(fn_retaddr_ofs) (parent_ra s) = Some m3 ->
      rs' = undef_regs destroyed_at_function_entry rs ->
      step ge return_address_offset
        (Callstate s fb rs m) E0
        (State s fb (Vptr stk Ptrofs.zero) f.(fn_code) rs' m3)
  | exec_function_external :
      forall s fb rs m t rs' ef args res m',
      Genv.find_funct_ptr ge fb = Some (External ef) ->
      extcall_arguments rs m (parent_sp s) (ef_sig ef) args ->
      external_call ef ge args m t res m' ->
      rs' = set_pair (loc_result (ef_sig ef)) res (undef_caller_save_regs rs) ->
      step ge return_address_offset
        (Callstate s fb rs m) t
        (Returnstate s rs' m')
  | exec_return :
      forall s f sp ra c rs m,
      step ge return_address_offset
        (Returnstate (Stackframe f sp ra c :: s) rs m) E0
        (State s f sp c rs m).

Definition semantics (rao : function -> code -> ptrofs -> Prop) (p : program) :=
  Semantics (fun ge => step ge rao) (initial_state p) final_state
            (Genv.globalenv p).

Lemma mach_is_label_true_inv :
  forall lbl i,
    is_label lbl i = true ->
    i = Mlabel lbl.
Proof.
  intros lbl i H.
  destruct i; simpl in H; try discriminate.
  destruct (peq lbl l) as [E | N].
  - subst. reflexivity.
  - discriminate.
Qed.

Lemma mach_find_label_sound :
  forall lbl c c',
    find_label lbl c = Some c' ->
    exists prefix,
      c = prefix ++ Mlabel lbl :: c' /\
      Forall (fun i => is_label lbl i = false) prefix.
Proof.
  induction c as [| i c IH]; intros c' H.
  - discriminate.
  - simpl in H.
    destruct (is_label lbl i) eqn:Hi.
    + inversion H; subst.
      apply mach_is_label_true_inv in Hi.
      subst i.
      exists nil.
      split.
      * reflexivity.
      * constructor.
    + apply IH in H.
      destruct H as [prefix [Hc Hfor]].
      subst c.
      exists (i :: prefix).
      split.
      * reflexivity.
      * constructor; auto.
Qed.

Lemma mach_find_label_complete :
  forall lbl prefix c',
    Forall (fun i => is_label lbl i = false) prefix ->
    find_label lbl (prefix ++ Mlabel lbl :: c') = Some c'.
Proof.
  induction prefix as [| i prefix IH]; intros c' Hfor.
  - simpl.
    destruct (peq lbl lbl) as [E | N].
    + reflexivity.
    + exfalso; apply N; reflexivity.
  - inversion Hfor as [| ? ? Hi Htl]; subst.
    simpl.
    rewrite Hi.
    apply IH.
    exact Htl.
Qed.


(* Extracted target lemma. *)
Lemma mach_find_label_some_iff :
  forall lbl c c',
    find_label lbl c = Some c' <->
    exists prefix,
      c = prefix ++ Mlabel lbl :: c' /\
      Forall (fun i => is_label lbl i = false) prefix.
Proof.
  split.
  - apply mach_find_label_sound.
  - intros [prefix [Hc Hfor]].
    subst c.
    apply mach_find_label_complete.
    exact Hfor.
Qed.

End CoqLoad_8bc39f97713b.
