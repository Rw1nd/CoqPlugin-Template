(* Source: extracted_lemmas-gpt/compcert/compcert_53_backend_Conventions.v
   Target lemma: user_map_rpair_parameter_of_argument_all_registers_id
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_21a4a113dc00.
From compcert Require Import Coqlib.

From compcert Require Import AST.

From compcert Require Import Locations.

From compcert Require Export Conventions.

Require Import List.


(* Extracted target lemma. *)
Lemma user_map_rpair_parameter_of_argument_all_registers_id :
  forall rp,
  (forall l, In l (regs_of_rpair rp) ->
     match l with
     | R _ => True
     | S _ _ _ => False
     end) ->
  map_rpair parameter_of_argument rp = rp.
Proof.
  intros rp H.
  destruct rp as [l | l1 l2].
  - specialize (H l (or_introl eq_refl)).
    destruct l as [r | sl ofs ty]; simpl in *; auto; contradiction.
  - assert (H1:
      match l1 with
      | R _ => True
      | S _ _ _ => False
      end).
    { apply H. simpl. left. reflexivity. }
    assert (H2:
      match l2 with
      | R _ => True
      | S _ _ _ => False
      end).
    { apply H. simpl. right. left. reflexivity. }
    destruct l1 as [r1 | sl1 ofs1 ty1]; simpl in *; try contradiction.
    destruct l2 as [r2 | sl2 ofs2 ty2]; simpl in *; try contradiction.
    reflexivity.
Qed.

End CoqLoad_21a4a113dc00.
