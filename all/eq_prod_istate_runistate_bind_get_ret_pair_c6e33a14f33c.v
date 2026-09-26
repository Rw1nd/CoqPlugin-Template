(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_58_theories_Data_Monads_IStateMonad.v
   Target lemma: istate_get_get_fusion
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c6e33a14f33c.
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

Lemma istate_runIState_get_get :
  forall {s} (st : s),
    runIState
      (bind (get : istate s s s)
            (fun x : s =>
               bind (get : istate s s s)
                    (fun y : s => (ret (x, y) : istate s s (s * s)))))
      st = ((st, st), st).
Proof.
  intros s st.
  rewrite istate_runIState_bind.
  rewrite istate_runIState_get.
  rewrite istate_runIState_bind.
  rewrite istate_runIState_get.
  rewrite istate_runIState_ret.
  simpl.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma istate_get_get_fusion :
  forall {s} (st : s),
    runIState
      (bind (get : istate s s s)
            (fun x : s =>
               bind (get : istate s s s)
                    (fun y : s => (ret (x, y) : istate s s (s * s)))))
      st =
    runIState
      (bind (get : istate s s s)
            (fun x : s => (ret (x, x) : istate s s (s * s))))
      st.
Proof.
  intros s st.
  rewrite istate_runIState_get_get.
  rewrite istate_runIState_bind.
  rewrite istate_runIState_get.
  rewrite istate_runIState_ret.
  simpl.
  reflexivity.
Qed.

End CoqLoad_c6e33a14f33c.
