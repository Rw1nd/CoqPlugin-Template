(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_58_theories_Data_Monads_IStateMonad.v
   Target lemma: istate_put_establishes_invariant
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_842ce5245929.
Require Import ExtLib.Data.Monads.IStateMonad.

(* Local wrappers so this generated file can use unqualified [ret]/[bind]. *)
Definition ret {i a} (x : a) : istate i i a :=
  IXMonad.ret x.

Definition bind {i j k a b} (c : istate i j a) (g : a -> istate j k b) : istate i k b :=
  IXMonad.bind c g.

Lemma istate_runIState_put :
  forall {i o} (new : o) (st : i),
    runIState (put new : istate i o unit) st = (tt, new).
Proof.
  reflexivity.
Qed.

Lemma istate_execState_put :
  forall {i o} (new : o) (st : i),
    execState (put new : istate i o unit) st = new.
Proof.
  intros i o new st.
  unfold execState.
  rewrite istate_runIState_put.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma istate_put_establishes_invariant :
  forall {i o} (Inv : o -> Prop) (new : o) (st : i),
    Inv new ->
    Inv (execState (put new : istate i o unit) st).
Proof.
  intros i o Inv new st HInv.
  rewrite istate_execState_put.
  exact HInv.
Qed.

End CoqLoad_842ce5245929.
