(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_58_theories_Data_Monads_IStateMonad.v
   Target lemma: istate_runIState_eval_exec
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_abd96555c6c6.
Require Import ExtLib.Data.Monads.IStateMonad.

(* Local wrappers so this generated file can use unqualified [ret]/[bind]. *)
Definition ret {i a} (x : a) : istate i i a :=
  IXMonad.ret x.

Definition bind {i j k a b} (c : istate i j a) (g : a -> istate j k b) : istate i k b :=
  IXMonad.bind c g.


(* Extracted target lemma. *)
Lemma istate_runIState_eval_exec :
  forall {i s t} (c : istate i s t) (st : i),
    runIState c st = (evalState c st, execState c st).
Proof.
  intros i s t c st.
  unfold evalState, execState.
  destruct (runIState c st) as [x st'].
  reflexivity.
Qed.

End CoqLoad_abd96555c6c6.
