(* Source: extracted_lemmas-gpt/compcert/compcert_20_backend_Renumber.v
   Target lemma: transf_fundef_internal_preserves_metadata
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_863d86b41e65.
From compcert Require Import Coqlib.

From compcert Require Import Maps.

From compcert Require Import Postorder.

From compcert Require Import RTL.

Definition renum_pc (pnum : PTree.t positive) (pc : node) : node :=
  match pnum ! pc with
  | Some pc' => pc'
  | None => 1%positive
  end.

Definition renum_instr (pnum : PTree.t positive) (i : instruction) : instruction :=
  match i with
  | Inop s => Inop (renum_pc pnum s)
  | Iop op args res s => Iop op args res (renum_pc pnum s)
  | Iload chunk addr args res s => Iload chunk addr args res (renum_pc pnum s)
  | Istore chunk addr args src s => Istore chunk addr args src (renum_pc pnum s)
  | Icall sg ros args res s => Icall sg ros args res (renum_pc pnum s)
  | Itailcall sg ros args => Itailcall sg ros args
  | Ibuiltin ef args res s => Ibuiltin ef args res (renum_pc pnum s)
  | Icond cond args s1 s2 => Icond cond args (renum_pc pnum s1) (renum_pc pnum s2)
  | Ijumptable arg tbl => Ijumptable arg (List.map (renum_pc pnum) tbl)
  | Ireturn optres => Ireturn optres
  end.

Definition renum_node (pnum : PTree.t positive) (c' : code) (pc : node) (i : instruction) : code :=
  match pnum ! pc with
  | None => c'
  | Some pc' => PTree.set pc' (renum_instr pnum i) c'
  end.

Definition renum_cfg (pnum : PTree.t positive) (c : code) : code :=
  PTree.fold (renum_node pnum) c (PTree.empty instruction).

Definition transf_function (f : function) : function :=
  let pnum := postorder (successors_map f) f.(fn_entrypoint) in
  mkfunction f.(fn_sig) f.(fn_params) f.(fn_stacksize)
    (renum_cfg pnum f.(fn_code)) (renum_pc pnum f.(fn_entrypoint)).

Definition transf_fundef (fd : fundef) : fundef :=
  AST.transf_fundef transf_function fd.

Definition transf_program (p : program) : program :=
  AST.transform_program transf_fundef p.

Lemma transf_function_sig:
  forall f,
    fn_sig (transf_function f) = fn_sig f.
Proof.
  intros f.
  unfold transf_function.
  simpl.
  reflexivity.
Qed.

Lemma transf_function_params:
  forall f,
    fn_params (transf_function f) = fn_params f.
Proof.
  intros f.
  unfold transf_function.
  simpl.
  reflexivity.
Qed.

Lemma transf_function_stacksize:
  forall f,
    fn_stacksize (transf_function f) = fn_stacksize f.
Proof.
  intros f.
  unfold transf_function.
  simpl.
  reflexivity.
Qed.

Theorem transf_function_preserves_metadata:
  forall f,
    fn_sig (transf_function f) = fn_sig f /\
    fn_params (transf_function f) = fn_params f /\
    fn_stacksize (transf_function f) = fn_stacksize f.
Proof.
  intros f.
  split.
  - apply transf_function_sig.
  - split.
    + apply transf_function_params.
    + apply transf_function_stacksize.
Qed.


(* Extracted target lemma. *)
Theorem transf_fundef_internal_preserves_metadata:
  forall f,
    match transf_fundef (AST.Internal f) with
    | AST.Internal tf =>
        fn_sig tf = fn_sig f /\
        fn_params tf = fn_params f /\
        fn_stacksize tf = fn_stacksize f
    | AST.External _ => False
    end.
Proof.
  intros f.
  simpl.
  apply transf_function_preserves_metadata.
Qed.

End CoqLoad_863d86b41e65.
