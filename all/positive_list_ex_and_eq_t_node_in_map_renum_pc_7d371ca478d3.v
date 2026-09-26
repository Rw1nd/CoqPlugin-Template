(* Source: extracted_lemmas-gpt/compcert/compcert_20_backend_Renumber.v
   Target lemma: in_map_renum_pc_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7d371ca478d3.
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


(* Extracted target lemma. *)
Lemma in_map_renum_pc_inv:
  forall pnum tbl q,
    List.In q (List.map (renum_pc pnum) tbl) ->
    exists pc, List.In pc tbl /\ q = renum_pc pnum pc.
Proof.
  intros pnum tbl.
  induction tbl as [|a tbl IH]; intros q H; simpl in H.
  - contradiction.
  - destruct H as [H | H].
    + exists a. split.
      * left. reflexivity.
      * symmetry. exact H.
    + destruct (IH _ H) as [pc [H1 H2]].
      exists pc. split.
      * right. exact H1.
      * exact H2.
Qed.

End CoqLoad_7d371ca478d3.
