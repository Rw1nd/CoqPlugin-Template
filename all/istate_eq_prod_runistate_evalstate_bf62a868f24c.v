(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_58_theories_Data_Monads_IStateMonad.v
   Target lemma: istate_evalState_eq_of_runIState_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bf62a868f24c.
Require Import ExtLib.Data.Monads.IStateMonad.

(* Local wrappers so this generated file can use unqualified [ret]/[bind]. *)
Definition ret {i a} (x : a) : istate i i a :=
  IXMonad.ret x.

Definition bind {i j k a b} (c : istate i j a) (g : a -> istate j k b) : istate i k b :=
  IXMonad.bind c g.


(* Extracted target lemma. *)
Lemma istate_evalState_eq_of_runIState_eq :
  forall {i s t} (c1 c2 : istate i s t),
    (forall st : i, runIState c1 st = runIState c2 st) ->
    forall st : i, evalState c1 st = evalState c2 st.
Proof.
  intros i s t c1 c2 H st.
  unfold evalState.
  rewrite (H st).
  reflexivity.
Qed.

End CoqLoad_bf62a868f24c.
