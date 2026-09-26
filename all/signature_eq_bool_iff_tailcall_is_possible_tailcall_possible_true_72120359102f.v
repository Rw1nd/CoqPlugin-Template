(* Source: extracted_lemmas-gpt/compcert/compcert_53_backend_Conventions.v
   Target lemma: user_tailcall_is_possible_spec
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_72120359102f.
From compcert Require Import Coqlib.

From compcert Require Import AST.

From compcert Require Import Locations.

From compcert Require Export Conventions.

Require Import List.

Lemma user_forallb_registers_true_iff :
  forall (l: list loc),
  List.forallb
    (fun x =>
       match x with
       | R _ => true
       | S _ _ _ => false
       end) l = true <->
  forall x, In x l -> match x with
                     | R _ => True
                     | S _ _ _ => False
                     end.
Proof.
  induction l as [|a l IH]; simpl.
  - split.
    + intros _. intros x H. contradiction.
    + intros _. reflexivity.
  - destruct a as [r | sl ofs ty].
    + rewrite IH. split.
      * intros H x Hx.
        destruct Hx as [Hx | Hx].
        -- subst x. exact I.
        -- apply H. exact Hx.
      * intros H x Hx.
        apply H. right. exact Hx.
    + split.
      * discriminate.
      * intros H. exfalso.
        exact (H (S sl ofs ty) (or_introl eq_refl)).
Qed.


(* Extracted target lemma. *)
Lemma user_tailcall_is_possible_spec :
  forall sg,
  tailcall_is_possible sg = true <-> tailcall_possible sg.
Proof.
  intro sg.
  unfold tailcall_is_possible, tailcall_possible.
  apply user_forallb_registers_true_iff.
Qed.

End CoqLoad_72120359102f.
