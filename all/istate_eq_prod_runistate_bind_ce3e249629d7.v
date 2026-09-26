(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_58_theories_Data_Monads_IStateMonad.v
   Target lemma: istate_bind_associativity
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ce3e249629d7.
Require Import ExtLib.Data.Monads.IStateMonad.

(* Local wrappers so this generated file can use unqualified [ret]/[bind]. *)
Definition ret {i a} (x : a) : istate i i a :=
  IXMonad.ret x.

Definition bind {i j k a b} (c : istate i j a) (g : a -> istate j k b) : istate i k b :=
  IXMonad.bind c g.


(* Extracted target lemma. *)
Lemma istate_bind_associativity :
  forall {i s o p t u v}
         (c : istate i s t)
         (k : t -> istate s o u)
         (h : u -> istate o p v)
         (st : i),
    runIState (bind (bind c k) h) st =
    runIState (bind c (fun x : t => bind (k x) h)) st.
Proof.
  intros i s o p t u v c k h st.
  unfold bind.
  simpl.
  destruct (runIState c st) as [x st'].
  reflexivity.
Qed.

End CoqLoad_ce3e249629d7.
