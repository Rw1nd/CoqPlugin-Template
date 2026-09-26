(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_3_theories_Data_Member.v
   Target lemma: NoDup_member_index_unique
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b63729d3ab86.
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

Theorem NoDup_member_unique :
  forall x ls (m1 m2 : member x ls),
    NoDup ls ->
    m1 = m2.
Admitted.


(* Extracted target lemma. *)
Corollary NoDup_member_index_unique :
  forall x ls (m1 m2 : member x ls),
    NoDup ls ->
    to_nat m1 = to_nat m2.
Proof.
  intros x ls m1 m2 Hnd.
  pose proof (NoDup_member_unique x ls m1 m2 Hnd) as ->.
  reflexivity.
Qed.

End MemberLemmas.
End CoqLoad_b63729d3ab86.
