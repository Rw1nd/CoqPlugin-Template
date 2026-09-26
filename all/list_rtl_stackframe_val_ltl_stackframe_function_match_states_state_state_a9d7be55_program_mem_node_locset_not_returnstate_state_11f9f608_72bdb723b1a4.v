(* Source: extracted_lemmas-gpt/compcert/compcert_30_backend_Allocproof.v
   Target lemma: match_states_return_not_state
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_72bdb723b1a4.
From Coq Require Import FunInd FSets.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Linking Lattice Kildall.

From compcert Require Import Values Memory Globalenvs Events Smallstep.

From compcert Require Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.

Definition wf_move (m : move) : Prop :=
  match m with
  | MV (S _ _ _) (S _ _ _) => False
  | _ => True
  end.

Definition wf_moves (mv : moves) : Prop := List.Forall wf_move mv.

Definition expand_move (m : move) : LTL.instruction :=
  match m with
  | MV (R src) (R dst) => LTL.Lop Omove (src :: nil) dst
  | MV (S sl ofs ty) (R dst) => LTL.Lgetstack sl ofs ty dst
  | MV (R src) (S sl ofs ty) => LTL.Lsetstack src sl ofs ty
  | MV (S _ _ _) (S _ _ _) => LTL.Lreturn
  | MVmakelong src1 src2 dst => LTL.Lop Omakelong (src1 :: src2 :: nil) dst
  | MVlowlong src dst => LTL.Lop Olowlong (src :: nil) dst
  | MVhighlong src dst => LTL.Lop Ohighlong (src :: nil) dst
  end.

Definition expand_moves (mv : moves) (k : LTL.bblock) : LTL.bblock :=
  List.app (List.map expand_move mv) k.

Inductive expand_block_shape :
  block_shape -> RTL.instruction -> LTL.bblock -> Prop :=
  | ebs_nop :
      forall mv s k,
      wf_moves mv ->
      expand_block_shape (BSnop mv s) (RTL.Inop s)
        (expand_moves mv (LTL.Lbranch s :: k))
  | ebs_move :
      forall src dst mv s k,
      wf_moves mv ->
      expand_block_shape (BSmove src dst mv s)
        (RTL.Iop Omove (src :: nil) dst s)
        (expand_moves mv (LTL.Lbranch s :: k))
  | ebs_makelong :
      forall src1 src2 dst mv s k,
      wf_moves mv ->
      Archi.splitlong = true ->
      expand_block_shape (BSmakelong src1 src2 dst mv s)
        (RTL.Iop Omakelong (src1 :: src2 :: nil) dst s)
        (expand_moves mv (LTL.Lbranch s :: k))
  | ebs_lowlong :
      forall src dst mv s k,
      wf_moves mv ->
      Archi.splitlong = true ->
      expand_block_shape (BSlowlong src dst mv s)
        (RTL.Iop Olowlong (src :: nil) dst s)
        (expand_moves mv (LTL.Lbranch s :: k))
  | ebs_highlong :
      forall src dst mv s k,
      wf_moves mv ->
      Archi.splitlong = true ->
      expand_block_shape (BShighlong src dst mv s)
        (RTL.Iop Ohighlong (src :: nil) dst s)
        (expand_moves mv (LTL.Lbranch s :: k))
  | ebs_op :
      forall op args res mv1 args' res' mv2 s k,
      wf_moves mv1 ->
      wf_moves mv2 ->
      expand_block_shape (BSop op args res mv1 args' res' mv2 s)
        (RTL.Iop op args res s)
        (expand_moves mv1
           (LTL.Lop op args' res' :: expand_moves mv2 (LTL.Lbranch s :: k)))
  | ebs_op_dead :
      forall op args res mv s k,
      wf_moves mv ->
      expand_block_shape (BSopdead op args res mv s)
        (RTL.Iop op args res s)
        (expand_moves mv (LTL.Lbranch s :: k))
  | ebs_load :
      forall chunk addr args dst mv1 args' dst' mv2 s k,
      wf_moves mv1 ->
      wf_moves mv2 ->
      expand_block_shape (BSload chunk addr args dst mv1 args' dst' mv2 s)
        (RTL.Iload chunk addr args dst s)
        (expand_moves mv1
           (LTL.Lload chunk addr args' dst' :: expand_moves mv2 (LTL.Lbranch s :: k)))
  | ebs_load2 :
      forall addr addr2 args dst mv1 args1' dst1' mv2 args2' dst2' mv3 s k,
      wf_moves mv1 ->
      wf_moves mv2 ->
      wf_moves mv3 ->
      Archi.splitlong = true ->
      offset_addressing addr 4 = Some addr2 ->
      expand_block_shape
        (BSload2 addr addr2 args dst mv1 args1' dst1' mv2 args2' dst2' mv3 s)
        (RTL.Iload Mint64 addr args dst s)
        (expand_moves mv1
           (LTL.Lload Mint32 addr args1' dst1'
            :: expand_moves mv2
                 (LTL.Lload Mint32 addr2 args2' dst2'
                  :: expand_moves mv3 (LTL.Lbranch s :: k))))
  | ebs_load2_1 :
      forall addr args dst mv1 args' dst' mv2 s k,
      wf_moves mv1 ->
      wf_moves mv2 ->
      Archi.splitlong = true ->
      expand_block_shape (BSload2_1 addr args dst mv1 args' dst' mv2 s)
        (RTL.Iload Mint64 addr args dst s)
        (expand_moves mv1
           (LTL.Lload Mint32 addr args' dst' :: expand_moves mv2 (LTL.Lbranch s :: k)))
  | ebs_load2_2 :
      forall addr addr2 args dst mv1 args' dst' mv2 s k,
      wf_moves mv1 ->
      wf_moves mv2 ->
      Archi.splitlong = true ->
      offset_addressing addr 4 = Some addr2 ->
      expand_block_shape (BSload2_2 addr addr2 args dst mv1 args' dst' mv2 s)
        (RTL.Iload Mint64 addr args dst s)
        (expand_moves mv1
           (LTL.Lload Mint32 addr2 args' dst' :: expand_moves mv2 (LTL.Lbranch s :: k)))
  | ebs_load_dead :
      forall chunk addr args dst mv s k,
      wf_moves mv ->
      expand_block_shape (BSloaddead chunk addr args dst mv s)
        (RTL.Iload chunk addr args dst s)
        (expand_moves mv (LTL.Lbranch s :: k))
  | ebs_store :
      forall chunk addr args src mv1 args' src' s k,
      wf_moves mv1 ->
      expand_block_shape (BSstore chunk addr args src mv1 args' src' s)
        (RTL.Istore chunk addr args src s)
        (expand_moves mv1 (LTL.Lstore chunk addr args' src' :: LTL.Lbranch s :: k))
  | ebs_store2 :
      forall addr addr2 args src mv1 args1' src1' mv2 args2' src2' s k,
      wf_moves mv1 ->
      wf_moves mv2 ->
      Archi.splitlong = true ->
      offset_addressing addr 4 = Some addr2 ->
      expand_block_shape
        (BSstore2 addr addr2 args src mv1 args1' src1' mv2 args2' src2' s)
        (RTL.Istore Mint64 addr args src s)
        (expand_moves mv1
           (LTL.Lstore Mint32 addr args1' src1'
            :: expand_moves mv2
                 (LTL.Lstore Mint32 addr2 args2' src2' :: LTL.Lbranch s :: k)))
  | ebs_call :
      forall sg ros args res mv1 ros' mv2 s k,
      wf_moves mv1 ->
      wf_moves mv2 ->
      expand_block_shape (BScall sg ros args res mv1 ros' mv2 s)
        (RTL.Icall sg ros args res s)
        (expand_moves mv1
           (LTL.Lcall sg ros' :: expand_moves mv2 (LTL.Lbranch s :: k)))
  | ebs_tailcall :
      forall sg ros args mv ros' k,
      wf_moves mv ->
      expand_block_shape (BStailcall sg ros args mv ros')
        (RTL.Itailcall sg ros args)
        (expand_moves mv (LTL.Ltailcall sg ros' :: k))
  | ebs_builtin :
      forall ef args res mv1 args' res' mv2 s k,
      wf_moves mv1 ->
      wf_moves mv2 ->
      expand_block_shape (BSbuiltin ef args res mv1 args' res' mv2 s)
        (RTL.Ibuiltin ef args res s)
        (expand_moves mv1
           (LTL.Lbuiltin ef args' res' :: expand_moves mv2 (LTL.Lbranch s :: k)))
  | ebs_cond :
      forall cond args mv args' s1 s2 k,
      wf_moves mv ->
      expand_block_shape (BScond cond args mv args' s1 s2)
        (RTL.Icond cond args s1 s2)
        (expand_moves mv (LTL.Lcond cond args' s1 s2 :: k))
  | ebs_jumptable :
      forall arg mv arg' tbl k,
      wf_moves mv ->
      expand_block_shape (BSjumptable arg mv arg' tbl)
        (RTL.Ijumptable arg tbl)
        (expand_moves mv (LTL.Ljumptable arg' tbl :: k))
  | ebs_return :
      forall optarg mv k,
      wf_moves mv ->
      expand_block_shape (BSreturn optarg mv) (RTL.Ireturn optarg)
        (expand_moves mv (LTL.Lreturn :: k)).

Definition match_prog (p : RTL.program) (tp : LTL.program) :=
  match_program (fun _ f tf => transf_fundef f = OK tf) eq p tp.

Definition sel_val (k : equation_kind) (v : val) : val :=
  match k with
  | Full => v
  | Low => Val.loword v
  | High => Val.hiword v
  end.

Definition satisf (rs : regset) (ls : locset) (e : eqs) : Prop :=
  forall q,
  EqSet.In q e ->
  Val.lessdef (sel_val (ekind q) rs # (ereg q)) (ls (eloc q)).

Inductive transf_function_spec (f : RTL.function) (tf : LTL.function) : Prop :=
  transf_function_spec_intro :
    forall env an mv k e1 e2,
      wt_function f env ->
      analyze f env (pair_codes f tf) = Some an ->
      (LTL.fn_code tf) ! (LTL.fn_entrypoint tf) =
      Some (expand_moves mv (LTL.Lbranch (RTL.fn_entrypoint f) :: k)) ->
      wf_moves mv ->
      transfer f env (pair_codes f tf) (RTL.fn_entrypoint f)
        an !! (RTL.fn_entrypoint f) =
      OK e1 ->
      track_moves env mv e1 = Some e2 ->
      compat_entry (RTL.fn_params f) (loc_parameters (LTL.fn_sig tf)) e2 = true ->
      can_undef destroyed_at_function_entry e2 = true ->
      RTL.fn_stacksize f = LTL.fn_stacksize tf ->
      RTL.fn_sig f = LTL.fn_sig tf ->
      transf_function_spec f tf.

Section MATCHING.

Variable prog : RTL.program.

Variable tprog : LTL.program.

Let ge := Genv.globalenv prog.

Let tge := Genv.globalenv tprog.

Inductive match_stackframes :
  list RTL.stackframe -> list LTL.stackframe -> signature -> Prop :=
  | match_stackframes_nil :
      forall sg,
        sg.(sig_res) = Xint ->
        match_stackframes nil nil sg
  | match_stackframes_cons :
      forall res f sp pc rs s tf bb ls ts sg an e env
        (STACKS : match_stackframes s ts (LTL.fn_sig tf))
        (FUN : transf_function f = OK tf)
        (ANL : analyze f env (pair_codes f tf) = Some an)
        (EQ : transfer f env (pair_codes f tf) pc an !! pc = OK e)
        (WTF : wt_function f env)
        (WTRS : wt_regset env rs)
        (WTRES : env res = proj_sig_res sg)
        (STEPS : forall v ls1 m,
                 Val.lessdef v
                   (Locmap.getpair (map_rpair R (loc_result sg)) ls1) ->
                 Val.has_type v (env res) ->
                 agree_callee_save ls ls1 ->
                 exists ls2,
                   star LTL.step tge (LTL.Block ts tf sp bb ls1 m) E0
                     (LTL.State ts tf sp pc ls2 m) /\
                   satisf rs ls2 e),
      match_stackframes (RTL.Stackframe res f sp pc rs :: s)
        (LTL.Stackframe tf sp ls bb :: ts) sg.

Inductive match_states : RTL.state -> LTL.state -> Prop :=
  | match_states_intro :
      forall s f sp pc rs m ts tf ls m' an e env
        (STACKS : match_stackframes s ts (LTL.fn_sig tf))
        (FUN : transf_function f = OK tf)
        (ANL : analyze f env (pair_codes f tf) = Some an)
        (EQ : transfer f env (pair_codes f tf) pc an !! pc = OK e)
        (SAT : satisf rs ls e)
        (MEM : Mem.extends m m')
        (WTF : wt_function f env)
        (WTRS : wt_regset env rs),
      match_states (RTL.State s f sp pc rs m) (LTL.State ts tf sp pc ls m')
  | match_states_call :
      forall s f args m ts tf ls m'
        (STACKS : match_stackframes s ts (funsig tf))
        (FUN : transf_fundef f = OK tf)
        (ARGS : Val.lessdef_list args
                  (List.map (fun p => Locmap.getpair p ls)
                     (loc_arguments (funsig tf))))
        (AG : agree_callee_save (parent_locset ts) ls)
        (MEM : Mem.extends m m')
        (WTARGS : Val.has_type_list args (proj_sig_args (funsig tf))),
      match_states (RTL.Callstate s f args m) (LTL.Callstate ts tf ls m')
  | match_states_return :
      forall s res m ts ls m' sg
        (STACKS : match_stackframes s ts sg)
        (RES : Val.lessdef res
                 (Locmap.getpair (map_rpair R (loc_result sg)) ls))
        (AG : agree_callee_save (parent_locset ts) ls)
        (MEM : Mem.extends m m')
        (WTRES : Val.has_type res (proj_sig_res sg)),
      match_states (RTL.Returnstate s res m) (LTL.Returnstate ts ls m').


(* Extracted target lemma. *)
Lemma match_states_return_not_state :
  forall s res m ts tf sp pc ls m',
    ~ match_states (RTL.Returnstate s res m)
                   (LTL.State ts tf sp pc ls m').
Proof.
  intros s res m ts tf sp pc ls m' H.
  inversion H.
Qed.

End MATCHING.
End CoqLoad_72bdb723b1a4.
