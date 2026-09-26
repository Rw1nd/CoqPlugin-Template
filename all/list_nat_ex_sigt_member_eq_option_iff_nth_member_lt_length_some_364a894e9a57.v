(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_3_theories_Data_Member.v
   Target lemma: nth_member_some_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_364a894e9a57.
Require Import Coq.Lists.List.

Require Import Relations RelationClasses.

Require Import ExtLib.Core.RelDec.

Require Import ExtLib.Data.SigT.

Require Import ExtLib.Data.ListNth.

Require Import ExtLib.Data.Option.

Require Import ExtLib.Tactics.Injection.

Require Import ExtLib.Tactics.EqDep.

Require Import Lia.

Section MemberLemmas.

Context {T : Type}.

Inductive member (a : T) : list T -> Type :=
| MZ : forall ls, member a (a :: ls)
| MN : forall l ls, member a ls -> member a (l :: ls).

Arguments member a _%list_scope.

Arguments MZ {a} ls%list_scope.

Arguments MN {a} l [ls]%list_scope _.

Definition get_next {ls y x} (m : member x (y :: ls)) : option (member x ls) :=
  match
    m in (member _ ls')
    return
      match ls' with
      | nil => unit
      | _ :: ls' => option (member x ls')
      end
  with
  | MZ _ => None
  | MN _ m' => Some m'
  end.

Fixpoint nth_member (ls : list T) (n : nat) {struct n} :
  option {x : T & member x ls} :=
  match ls as ls return option {x : T & member x ls} with
  | nil => None
  | l :: ls =>
      match n with
      | O => Some (existT _ l (@MZ l ls))
      | S n =>
          match nth_member ls n with
          | Some (existT _ v m) => Some (existT _ v (MN l m))
          | None => None
          end
      end
  end.

Fixpoint to_nat {a ls} (m : member a ls) : nat :=
  match m with
  | MZ _ => 0
  | MN _ m' => S (to_nat m')
  end.

Lemma to_nat_lt_length :
  forall x ls (m : member x ls),
    to_nat m < length ls.
Proof.
  intros x ls m.
  induction m as [ls'|l ls' m' IH].
  - simpl. lia.
  - simpl. lia.
Qed.

Theorem nth_member_sound :
  forall ls n (xm : {x : T & member x ls}),
    nth_member ls n = Some xm ->
    to_nat (projT2 xm) = n.
Admitted.

Theorem nth_member_in_bounds :
  forall ls n (xm : {x : T & member x ls}),
    nth_member ls n = Some xm ->
    n < length ls.
Proof.
  intros ls n xm H.
  pose proof (nth_member_sound ls n xm H) as Hidx.
  rewrite <- Hidx.
  apply to_nat_lt_length.
Qed.

Theorem nth_member_complete :
  forall ls n,
    n < length ls ->
    exists xm : {x : T & member x ls}, nth_member ls n = Some xm.
Proof.
  induction ls as [|l ls IH]; intros [|n] Hlt; simpl in Hlt.
  - lia.
  - lia.
  - exists (existT _ l (@MZ l ls)).
    reflexivity.
  - destruct (IH n) as [xm Hxm].
    + lia.
    + destruct xm as [x m].
      exists (existT _ x (MN l m)).
      simpl.
      now rewrite Hxm.
Qed.


(* Extracted target lemma. *)
Theorem nth_member_some_iff :
  forall ls n,
    (exists xm : {x : T & member x ls}, nth_member ls n = Some xm) <->
    n < length ls.
Proof.
  intros ls n.
  split.
  - intros [xm Hxm].
    eapply nth_member_in_bounds.
    exact Hxm.
  - intro Hlt.
    apply nth_member_complete.
    exact Hlt.
Qed.

End MemberLemmas.
End CoqLoad_364a894e9a57.
