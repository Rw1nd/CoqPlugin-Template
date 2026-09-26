(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_3_theories_Data_Member.v
   Target lemma: split_member_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e6f6ffe371dd.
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

Theorem split_member :
  forall pre suf x,
    exists m : member x (pre ++ x :: suf), to_nat m = length pre.
Proof.
  induction pre as [|y pre IH]; intros suf x.
  - exists (@MZ x suf).
    reflexivity.
  - destruct (IH suf x) as [m Hm].
    exists (MN y m).
    simpl.
    now rewrite Hm.
Qed.


(* Extracted target lemma. *)
Corollary split_member_eq :
  forall ls pre suf x,
    ls = pre ++ x :: suf ->
    exists m : member x ls, to_nat m = length pre.
Proof.
  intros ls pre suf x H.
  subst ls.
  apply split_member.
Qed.

End MemberLemmas.
End CoqLoad_e6f6ffe371dd.
