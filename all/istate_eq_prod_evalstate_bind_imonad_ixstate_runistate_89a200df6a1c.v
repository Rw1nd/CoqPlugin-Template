(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_58_theories_Data_Monads_IStateMonad.v
   Target lemma: istate_evalState_bind
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_89a200df6a1c.
Require Import ExtLib.Data.Monads.IStateMonad.

(* Local wrappers so this generated file can use unqualified [ret]/[bind]. *)
Definition ret {i a} (x : a) : istate i i a :=
  IXMonad.ret x.

Definition bind {i j k a b} (c : istate i j a) (g : a -> istate j k b) : istate i k b :=
  IXMonad.bind c g.

Lemma istate_runIState_bind :
  forall {i s o t u} (c : istate i s t) (k : t -> istate s o u) (st : i),
    runIState (IXMonad.bind c k) st =
    let (x, st') := runIState c st in
    runIState (k x) st'.
Proof.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma istate_evalState_bind :
  forall {i s o t u} (c : istate i s t) (k : t -> istate s o u) (st : i),
    evalState (IXMonad.bind c k) st =
    let (x, st') := runIState c st in
    evalState (k x) st'.
Proof.
  intros i s o t u c k st.
  unfold evalState.
  rewrite istate_runIState_bind.
  destruct (runIState c st) as [x st'].
  reflexivity.
Qed.

End CoqLoad_89a200df6a1c.
