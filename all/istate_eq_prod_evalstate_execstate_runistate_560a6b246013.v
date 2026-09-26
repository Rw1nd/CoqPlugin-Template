(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_58_theories_Data_Monads_IStateMonad.v
   Target lemma: istate_runIState_eq_of_eval_exec_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_560a6b246013.
Require Import ExtLib.Data.Monads.IStateMonad.

(* Local wrappers so this generated file can use unqualified [ret]/[bind]. *)
Definition ret {i a} (x : a) : istate i i a :=
  IXMonad.ret x.

Definition bind {i j k a b} (c : istate i j a) (g : a -> istate j k b) : istate i k b :=
  IXMonad.bind c g.

Lemma istate_runIState_eval_exec :
  forall {i s t} (c : istate i s t) (st : i),
    runIState c st = (evalState c st, execState c st).
Proof.
  intros i s t c st.
  unfold evalState, execState.
  destruct (runIState c st) as [x st'].
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma istate_runIState_eq_of_eval_exec_eq :
  forall {i s t} (c1 c2 : istate i s t),
    (forall st : i, evalState c1 st = evalState c2 st) ->
    (forall st : i, execState c1 st = execState c2 st) ->
    forall st : i, runIState c1 st = runIState c2 st.
Proof.
  intros i s t c1 c2 Heval Hexec st.
  rewrite (istate_runIState_eval_exec c1 st).
  rewrite (istate_runIState_eval_exec c2 st).
  rewrite (Heval st).
  rewrite (Hexec st).
  reflexivity.
Qed.

End CoqLoad_560a6b246013.
