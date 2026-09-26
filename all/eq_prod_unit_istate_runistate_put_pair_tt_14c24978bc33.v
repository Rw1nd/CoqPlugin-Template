(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_58_theories_Data_Monads_IStateMonad.v
   Target lemma: istate_runIState_put
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_14c24978bc33.
Require Import ExtLib.Data.Monads.IStateMonad.

(* Local wrappers so this generated file can use unqualified [ret]/[bind]. *)
Definition ret {i a} (x : a) : istate i i a :=
  IXMonad.ret x.

Definition bind {i j k a b} (c : istate i j a) (g : a -> istate j k b) : istate i k b :=
  IXMonad.bind c g.


(* Extracted target lemma. *)
Lemma istate_runIState_put :
  forall {i o} (new : o) (st : i),
    runIState (put new : istate i o unit) st = (tt, new).
Proof.
  reflexivity.
Qed.

End CoqLoad_14c24978bc33.
