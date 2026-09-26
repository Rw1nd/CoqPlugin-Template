(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_58_theories_Data_Monads_IStateMonad.v
   Target lemma: istate_bind_congr_right
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5238243c4ddf.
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
Lemma istate_bind_congr_right :
  forall {i s o t u} (c : istate i s t) (k1 k2 : t -> istate s o u),
    (forall (x : t) (st : s), runIState (k1 x) st = runIState (k2 x) st) ->
    forall st : i, runIState (bind c k1) st = runIState (bind c k2) st.
Proof.
  intros i s o t u c k1 k2 Heq st.
  unfold bind.
  rewrite (istate_runIState_bind c k1 st).
  rewrite (istate_runIState_bind c k2 st).
  destruct (runIState c st) as [x st'].
  apply Heq.
Qed.

End CoqLoad_5238243c4ddf.
