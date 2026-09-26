(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_58_theories_Data_Monads_IStateMonad.v
   Target lemma: istate_ret_preserves_invariant
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fa5dc5e52bb2.
Require Import ExtLib.Data.Monads.IStateMonad.

(* Local wrappers so this generated file can use unqualified [ret]/[bind]. *)
Definition ret {i a} (x : a) : istate i i a :=
  IXMonad.ret x.

Definition bind {i j k a b} (c : istate i j a) (g : a -> istate j k b) : istate i k b :=
  IXMonad.bind c g.

Lemma istate_runIState_ret :
  forall {i t} (x : t) (st : i),
    runIState (IXMonad.ret x : istate i i t) st = (x, st).
Proof.
  reflexivity.
Qed.

Lemma istate_execState_ret :
  forall {i t} (x : t) (st : i),
    execState (IXMonad.ret x : istate i i t) st = st.
Proof.
  intros i t x st.
  unfold execState.
  rewrite istate_runIState_ret.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma istate_ret_preserves_invariant :
  forall {s t} (Inv : s -> Prop) (x : t) (st : s),
    Inv st ->
    Inv (execState (ret x : istate s s t) st).
Proof.
  intros s t Inv x st HInv.
  rewrite istate_execState_ret.
  exact HInv.
Qed.

End CoqLoad_fa5dc5e52bb2.
