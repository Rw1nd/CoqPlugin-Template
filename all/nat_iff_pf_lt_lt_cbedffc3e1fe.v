(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_17_theories_Data_Fin.v
   Target lemma: pf_lt_iff_lt
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_cbedffc3e1fe.
Require Coq.Lists.List.

Require Import ExtLib.Core.RelDec.

Require Import ExtLib.Tactics.EqDep.

Require Import ExtLib.Tactics.Injection.

Require Import Coq.Arith.PeanoNat.

Fixpoint pf_lt (n m : nat) : Prop :=
  match n, m with
  | 0, S _ => True
  | S n, S m => pf_lt n m
  | _, _ => False
  end.

Inductive fin : nat -> Type :=
| F0 : forall {n}, fin (S n)
| FS : forall {n}, fin n -> fin (S n).

Arguments fin _%nat_scope.

Arguments F0 {n}%nat_scope.

Arguments FS {n}%nat_scope _.

Fixpoint fin_all (n : nat) : list (fin n) :=
  match n as n return list (fin n) with
  | 0 => nil
  | S n => F0 :: List.map FS (fin_all n)
  end.

Definition fin0_elim (f : fin 0) : forall T, T :=
  match f in fin n return match n with
                          | 0 => forall T, T
                          | _ => unit
                          end with
  | F0 => tt
  | FS _ => tt
  end.

Fixpoint make (m n : nat) {struct m} : pf_lt n m -> fin m :=
  match n as n0, m as m0 return pf_lt n0 m0 -> fin m0 with
  | 0, 0 => fun pf => False_rect _ pf
  | 0, S m' => fun _ => F0
  | S n', 0 => fun pf => False_rect _ pf
  | S n', S m' => fun pf => FS (make m' n' pf)
  end.

Fixpoint fin_to_nat {n} (x : fin n) : nat :=
  match x with
  | F0 => 0
  | FS x => S (fin_to_nat x)
  end.

(* The injectivity of [fin_to_nat] is not required for compilation.
   If needed later, it can be proved using structural induction on [fin]. *)

Definition fin_eq_dec {n} (x : fin n) : fin n -> bool :=
  fun y => Nat.eqb (fin_to_nat x) (fin_to_nat y).

Lemma pf_lt_lt : forall n m, pf_lt n m -> n < m.
Proof.
  induction n as [|n IH]; destruct m as [|m]; simpl; intros H.
  - destruct H.
  - apply Nat.lt_0_succ.
  - destruct H.
  - apply (proj1 (Nat.succ_lt_mono n m)).
    apply IH.
    exact H.
Qed.

Lemma lt_pf_lt : forall n m, n < m -> pf_lt n m.
Proof.
  induction n as [|n IH]; destruct m as [|m]; simpl; intros H.
  - inversion H.
  - exact I.
  - inversion H.
  - apply IH.
    apply (proj2 (Nat.succ_lt_mono n m)).
    exact H.
Qed.


(* Extracted target lemma. *)
Lemma pf_lt_iff_lt : forall n m, pf_lt n m <-> n < m.
Proof.
  intros n m.
  split.
  - apply pf_lt_lt.
  - apply lt_pf_lt.
Qed.

End CoqLoad_cbedffc3e1fe.
