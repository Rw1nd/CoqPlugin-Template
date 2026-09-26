(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_87_theories_Data_Monads_IdentityMonad.v
   Target lemma: mkIdent_congr
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3c87d542fa09.
Require Import ExtLib.Structures.Monad.

Inductive ident (A : Type) : Type :=
| mkIdent { unIdent : A }.

Arguments mkIdent {A} _.

(* Some Coq versions don't expose the constructor field as a projection automatically.
   Define it explicitly so the rest of this file is version-stable. *)
Definition unIdent {A : Type} (x : ident A) : A :=
  match x with
  | mkIdent a => a
  end.


(* Extracted target lemma. *)
Lemma mkIdent_congr :
  forall (A : Type) (a b : A),
    a = b ->
    mkIdent a = mkIdent b.
Proof.
  intros A a b H.
  subst.
  reflexivity.
Qed.

End CoqLoad_3c87d542fa09.
