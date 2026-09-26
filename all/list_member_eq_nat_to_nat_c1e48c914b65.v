(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_3_theories_Data_Member.v
   Target lemma: same_index_same_value
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c1e48c914b65.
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

Lemma member_nth_error :
  forall ls x (m : member x ls),
    nth_error ls (to_nat m) = Some x.
Proof.
  intros ls x m.
  induction m as [ls'|l ls' m' IH].
  - simpl. reflexivity.
  - simpl. exact IH.
Qed.


(* Extracted target lemma. *)
Theorem same_index_same_value :
  forall ls x y (m1 : member x ls) (m2 : member y ls),
    to_nat m1 = to_nat m2 ->
    x = y.
Proof.
  intros ls x y m1 m2 H.
  pose proof (member_nth_error ls x m1) as H1.
  pose proof (member_nth_error ls y m2) as H2.
  rewrite H in H1.
  rewrite H1 in H2.
  inversion H2.
  reflexivity.
Qed.

End MemberLemmas.
End CoqLoad_c1e48c914b65.
