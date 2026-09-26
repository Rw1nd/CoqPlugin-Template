(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_58_theories_Data_Monads_IStateMonad.v
   Target lemma: istate_modify_preserves_invariant
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a230a2d9b072.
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


(* Extracted target lemma. *)
Lemma istate_modify_preserves_invariant :
  forall {s} (Inv : s -> Prop) (f : s -> s),
    (forall st : s, Inv st -> Inv (f st)) ->
    forall st : s, Inv st -> Inv (execState (modify f : istate s s s) st).
Proof.
  intros s Inv f Hpres st HInv.
  rewrite istate_execState_modify.
  apply Hpres.
  exact HInv.
Qed.

End CoqLoad_a230a2d9b072.
