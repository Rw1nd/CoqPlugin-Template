(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_58_theories_Data_Monads_IStateMonad.v
   Target lemma: istate_put_get_read_after_write
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b4678e127e02.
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


(* Extracted target lemma. *)
Lemma istate_put_get_read_after_write :
  forall {s} (st0 st1 : s),
    runIState
      (bind (put st1 : istate s s unit)
            (fun _ : unit => (get : istate s s s)))
      st0 = (st1, st1).
Proof.
  intros s st0 st1.
  rewrite istate_runIState_bind.
  rewrite istate_runIState_put.
  rewrite istate_runIState_get.
  simpl.
  reflexivity.
Qed.

End CoqLoad_b4678e127e02.
