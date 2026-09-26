(* Source: extracted_lemmas-gpt/compcert/compcert_53_backend_Conventions.v
   Target lemma: user_tailcall_is_possible_false_iff_exists_stack
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_595f08365af3.
From compcert Require Import Coqlib.

From compcert Require Import AST.

From compcert Require Import Locations.

From compcert Require Export Conventions.

Require Import List.

Lemma user_forallb_registers_false_iff_exists_stack :
  forall (l: list loc),
  List.forallb
    (fun x =>
       match x with
       | R _ => true
       | S _ _ _ => false
       end) l = false <->
  exists sl ofs ty, In (S sl ofs ty) l.
Proof.
  induction l as [|a l IH]; simpl.
  - split.
    + discriminate.
    + intros (sl & ofs & ty & H). contradiction.
  - destruct a as [r | sl ofs ty].
    + rewrite IH. split.
      * intros (sl' & ofs' & ty' & H).
        exists sl', ofs', ty'. right. exact H.
      * intros (sl' & ofs' & ty' & H).
        destruct H as [H | H].
        -- inversion H.
        -- exists sl', ofs', ty'. exact H.
    + split.
      * intros _. exists sl, ofs, ty. left. reflexivity.
      * intros _. reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma user_tailcall_is_possible_false_iff_exists_stack :
  forall sg,
  tailcall_is_possible sg = false <->
  exists sl ofs ty, In (S sl ofs ty) (regs_of_rpairs (loc_arguments sg)).
Proof.
  intro sg.
  unfold tailcall_is_possible.
  apply user_forallb_registers_false_iff_exists_stack.
Qed.

End CoqLoad_595f08365af3.
