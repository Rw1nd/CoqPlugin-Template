(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_58_theories_Data_Monads_IStateMonad.v
   Target lemma: istate_put__establishes_invariant
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_50e81cc00dd0.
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

Lemma istate_runIState_put :
  forall {i o} (new : o) (st : i),
    runIState (put new : istate i o unit) st = (tt, new).
Proof.
  reflexivity.
Qed.

Lemma istate_runIState_put_ :
  forall {i o} (new : o) (st : i),
    runIState (put_ new : istate i o unit) st = (tt, new).
Proof.
  intros i o new st.
  unfold put_.
  rewrite istate_runIState_bind.
  rewrite istate_runIState_put.
  rewrite istate_runIState_ret.
  simpl.
  reflexivity.
Qed.

Lemma istate_execState_put_ :
  forall {i o} (new : o) (st : i),
    execState (put_ new : istate i o unit) st = new.
Proof.
  intros i o new st.
  unfold execState.
  rewrite istate_runIState_put_.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma istate_put__establishes_invariant :
  forall {i o} (Inv : o -> Prop) (new : o) (st : i),
    Inv new ->
    Inv (execState (put_ new : istate i o unit) st).
Proof.
  intros i o Inv new st HInv.
  rewrite istate_execState_put_.
  exact HInv.
Qed.

End CoqLoad_50e81cc00dd0.
