(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_58_theories_Data_Monads_IStateMonad.v
   Target lemma: istate_execState_modify_same_as_modify_
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_51d0b6a8530f.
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

Lemma istate_runIState_bind :
  forall {i s o t u} (c : istate i s t) (k : t -> istate s o u) (st : i),
    runIState (IXMonad.bind c k) st =
    let (x, st') := runIState c st in
    runIState (k x) st'.
Proof.
  reflexivity.
Qed.

Lemma istate_runIState_get :
  forall {i} (st : i),
    runIState (get : istate i i i) st = (st, st).
Proof.
  reflexivity.
Qed.

Lemma istate_runIState_put :
  forall {i o} (new : o) (st : i),
    runIState (put new : istate i o unit) st = (tt, new).
Proof.
  reflexivity.
Qed.

Lemma istate_runIState_modify :
  forall {i o} (f : i -> o) (st : i),
    runIState (modify f : istate i o i) st = (st, f st).
Proof.
  intros i o f st.
  unfold modify.
  rewrite istate_runIState_bind.
  rewrite istate_runIState_get.
  rewrite istate_runIState_bind.
  rewrite istate_runIState_put.
  rewrite istate_runIState_ret.
  simpl.
  reflexivity.
Qed.

Lemma istate_execState_modify :
  forall {i o} (f : i -> o) (st : i),
    execState (modify f : istate i o i) st = f st.
Proof.
  intros i o f st.
  unfold execState.
  rewrite istate_runIState_modify.
  reflexivity.
Qed.

Lemma istate_runIState_modify_ :
  forall {i o} (f : i -> o) (st : i),
    runIState (modify_ f : istate i o unit) st = (tt, f st).
Proof.
  intros i o f st.
  unfold modify_.
  rewrite istate_runIState_bind.
  rewrite istate_runIState_modify.
  rewrite istate_runIState_ret.
  simpl.
  reflexivity.
Qed.

Lemma istate_execState_modify_ :
  forall {i o} (f : i -> o) (st : i),
    execState (modify_ f : istate i o unit) st = f st.
Proof.
  intros i o f st.
  unfold execState.
  rewrite istate_runIState_modify_.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma istate_execState_modify_same_as_modify_ :
  forall {i o} (f : i -> o) (st : i),
    execState (modify f : istate i o i) st =
    execState (modify_ f : istate i o unit) st.
Proof.
  intros i o f st.
  rewrite istate_execState_modify.
  rewrite istate_execState_modify_.
  reflexivity.
Qed.

End CoqLoad_51d0b6a8530f.
