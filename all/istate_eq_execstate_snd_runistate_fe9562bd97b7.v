(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_58_theories_Data_Monads_IStateMonad.v
   Target lemma: istate_execState_snd
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fe9562bd97b7.
Require Import ExtLib.Data.Monads.IStateMonad.

(* Local wrappers so this generated file can use unqualified [ret]/[bind]. *)
Definition ret {i a} (x : a) : istate i i a :=
  IXMonad.ret x.

Definition bind {i j k a b} (c : istate i j a) (g : a -> istate j k b) : istate i k b :=
  IXMonad.bind c g.


(* Extracted target lemma. *)
Lemma istate_execState_snd :
  forall {i s t} (c : istate i s t) (st : i),
    execState c st = snd (runIState c st).
Proof.
  reflexivity.
Qed.

End CoqLoad_fe9562bd97b7.
