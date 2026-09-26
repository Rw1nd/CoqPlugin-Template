(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_58_theories_Data_Monads_IStateMonad.v
   Target lemma: istate_bind_preserves_invariant
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f396dc587ed0.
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

Lemma istate_execState_bind :
  forall {i s o t u} (c : istate i s t) (k : t -> istate s o u) (st : i),
    execState (IXMonad.bind c k) st =
    let (x, st') := runIState c st in
    execState (k x) st'.
Proof.
  intros i s o t u c k st.
  unfold execState.
  rewrite istate_runIState_bind.
  destruct (runIState c st) as [x st'].
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma istate_bind_preserves_invariant :
  forall {i s o t u}
         (P : i -> Prop) (Q : s -> Prop) (R : o -> Prop)
         (c : istate i s t) (k : t -> istate s o u),
    (forall st : i, P st -> Q (execState c st)) ->
    (forall (x : t) (st : s), Q st -> R (execState (k x) st)) ->
    forall st : i, P st -> R (execState (bind c k) st).
Proof.
  intros i s o t u P Q R c k Hc Hk st HP.
  unfold bind.
  rewrite (istate_execState_bind c k st).
  destruct (runIState c st) as [x st'] eqn:Hrun.
  apply Hk.
  specialize (Hc st HP).
  unfold execState in Hc.
  rewrite Hrun in Hc.
  exact Hc.
Qed.

End CoqLoad_f396dc587ed0.
