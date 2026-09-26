(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_58_theories_Data_Monads_IStateMonad.v
   Target lemma: istate_bind_left_identity
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_043cfef8114a.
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


(* Extracted target lemma. *)
Lemma istate_bind_left_identity :
  forall {i s t u} (x : t) (k : t -> istate i s u) (st : i),
    runIState (bind (ret x : istate i i t) k) st = runIState (k x) st.
Proof.
  intros i s t u x k st.
  rewrite istate_runIState_bind.
  rewrite istate_runIState_ret.
  reflexivity.
Qed.

End CoqLoad_043cfef8114a.
