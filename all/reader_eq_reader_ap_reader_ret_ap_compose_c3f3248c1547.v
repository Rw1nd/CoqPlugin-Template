(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_51_theories_Data_Monads_ReaderMonad.v
   Target lemma: reader_ap_composition
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c3f3248c1547.
Require Import ExtLib.Structures.Monads.

Require Import ExtLib.Structures.Monoid.

Require Import Coq.Logic.FunctionalExtensionality.

Set Implicit Arguments.

Definition ap_compose {A B C : Type} (f : B -> C) (g : A -> B) (x : A) : C :=
  f (g x).

Section ReaderTDef.

Context {S : Type}.

Context {m : Type -> Type}.

Record readerT (t : Type) : Type := mkReaderT { runReaderT : S -> m t }.

End ReaderTDef.

Arguments mkReaderT {S m t} _.

Arguments runReaderT {S m t} _ _.

Section ReaderDef.

Context {S : Type}.

Record reader (t : Type) : Type := mkReader { runReader : S -> t }.

Lemma reader_eq :
    forall t (r1 r2 : reader t),
      (forall s : S, runReader r1 s = runReader r2 s) ->
      r1 = r2.
  Proof.
    intros t r1 r2 H.
    destruct r1 as [f].
    destruct r2 as [g].
    simpl in H.
    f_equal.
    apply functional_extensionality.
    intro s.
    apply H.
  Qed.

End ReaderDef.

Arguments mkReader {S t} _.

Arguments runReader {S t} _ _.

Section ReaderOps.

Context {S : Type}.

Definition reader_ret {A : Type} (a : A) : reader A :=
    mkReader (fun (_ : S) => a).

Definition reader_bind {A B : Type} (r : reader A) (k : A -> reader B) : reader B :=
    mkReader (fun (s : S) => runReader (k (runReader r s)) s).

Definition reader_map {A B : Type} (f : A -> B) (r : reader A) : reader B :=
    mkReader (fun (s : S) => f (runReader r s)).

Definition reader_ap {A B : Type} (rf : reader (A -> B)) (ra : reader A) : reader B :=
    mkReader (fun (s : S) => runReader rf s (runReader ra s)).

Definition reader_ask : reader S :=
    mkReader (fun (s : S) => s).

Definition reader_asks {A : Type} (f : S -> A) : reader A :=
    mkReader f.

Definition reader_local {A : Type} (f : S -> S) (r : reader A) : reader A :=
    mkReader (fun (s : S) => runReader r (f s)).


(* Extracted target lemma. *)
Lemma reader_ap_composition :
    forall A B C (u : reader (B -> C)) (v : reader (A -> B)) (w : reader A),
      reader_ap (reader_ap (reader_ap (reader_ret (@ap_compose A B C)) u) v) w =
      reader_ap u (reader_ap v w).
  Proof.
    intros A B C u v w.
    apply reader_eq.
    intro s.
    reflexivity.
  Qed.

End ReaderOps.
End CoqLoad_c3f3248c1547.
