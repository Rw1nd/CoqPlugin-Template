(* Source: extracted_lemmas-gpt/compcert/compcert_20_backend_Renumber.v
   Target lemma: renum_instr_successors_length
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_69a3017dc373.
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

Lemma renum_instr_successors:
  forall pnum i,
    successors_instr (renum_instr pnum i) =
    List.map (renum_pc pnum) (successors_instr i).
Proof.
  intros pnum i.
  destruct i; reflexivity.
Qed.

Lemma length_map_renum_pc:
  forall pnum tbl,
    List.length (List.map (renum_pc pnum) tbl) = List.length tbl.
Proof.
  intros pnum tbl.
  induction tbl as [|a tbl IH].
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma renum_instr_successors_length:
  forall pnum i,
    List.length (successors_instr (renum_instr pnum i)) =
    List.length (successors_instr i).
Proof.
  intros pnum i.
  rewrite renum_instr_successors.
  apply length_map_renum_pc.
Qed.

End CoqLoad_69a3017dc373.
