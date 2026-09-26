(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_58_theories_Data_Monads_IStateMonad.v
   Target lemma: istate_bind_congr_left
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_61faf0ef695f.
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
Lemma istate_bind_congr_left :
  forall {i s o t u} (c1 c2 : istate i s t) (k : t -> istate s o u),
    (forall st : i, runIState c1 st = runIState c2 st) ->
    forall st : i, runIState (bind c1 k) st = runIState (bind c2 k) st.
Proof.
  intros i s o t u c1 c2 k Heq st.
  unfold bind.
  rewrite (istate_runIState_bind c1 k st).
  rewrite (istate_runIState_bind c2 k st).
  rewrite (Heq st).
  reflexivity.
Qed.

End CoqLoad_61faf0ef695f.
