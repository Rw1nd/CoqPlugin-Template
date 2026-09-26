(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_58_theories_Data_Monads_IStateMonad.v
   Target lemma: istate_get_preserves_invariant
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_883cff3e6da4.
Require Import ExtLib.Data.Monads.IStateMonad.

(* Local wrappers so this generated file can use unqualified [ret]/[bind]. *)
Definition ret {i a} (x : a) : istate i i a :=
  IXMonad.ret x.

Definition bind {i j k a b} (c : istate i j a) (g : a -> istate j k b) : istate i k b :=
  IXMonad.bind c g.

Lemma istate_runIState_get :
  forall {i} (st : i),
    runIState (get : istate i i i) st = (st, st).
Proof.
  reflexivity.
Qed.

Lemma istate_execState_get :
  forall {i} (st : i),
    execState (get : istate i i i) st = st.
Proof.
  intros i st.
  unfold execState.
  rewrite istate_runIState_get.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma istate_get_preserves_invariant :
  forall {s} (Inv : s -> Prop) (st : s),
    Inv st ->
    Inv (execState (get : istate s s s) st).
Proof.
  intros s Inv st HInv.
  rewrite istate_execState_get.
  exact HInv.
Qed.

End CoqLoad_883cff3e6da4.
