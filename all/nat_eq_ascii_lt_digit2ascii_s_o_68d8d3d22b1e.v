(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_6_theories_Data_Char.v
   Target lemma: digit2ascii_injective_lt16
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_68d8d3d22b1e.
Require Import Coq.Strings.Ascii.

Require Import ExtLib.Data.Bool.

Require Import ExtLib.Tactics.Consider.

Require Import ExtLib.Core.RelDec.

Export Ascii.

Require Import Coq.micromega.Lia.

Definition digit2ascii (n : nat) : Ascii.ascii :=
  match n with
  | 0 => "0"
  | 1 => "1"
  | 2 => "2"
  | 3 => "3"
  | 4 => "4"
  | 5 => "5"
  | 6 => "6"
  | 7 => "7"
  | 8 => "8"
  | 9 => "9"
  | n => ascii_of_nat (n - 10 + nat_of_ascii "A")
  end%char.

Definition chr_newline : ascii := Eval compute in ascii_of_nat 10.

Lemma nat_of_ascii_0 :
  nat_of_ascii "0"%char = 48.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma nat_of_ascii_9 :
  nat_of_ascii "9"%char = 57.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma nat_of_ascii_A :
  nat_of_ascii "A"%char = 65.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma nat_of_ascii_Z :
  nat_of_ascii "Z"%char = 90.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma digit2ascii_lt10 :
  forall n, n < 10 ->
    digit2ascii n = ascii_of_nat (nat_of_ascii "0"%char + n).
Proof.
  intros n H.
  destruct n as [|n]; simpl; [vm_compute; reflexivity|].
  destruct n as [|n]; simpl; [vm_compute; reflexivity|].
  destruct n as [|n]; simpl; [vm_compute; reflexivity|].
  destruct n as [|n]; simpl; [vm_compute; reflexivity|].
  destruct n as [|n]; simpl; [vm_compute; reflexivity|].
  destruct n as [|n]; simpl; [vm_compute; reflexivity|].
  destruct n as [|n]; simpl; [vm_compute; reflexivity|].
  destruct n as [|n]; simpl; [vm_compute; reflexivity|].
  destruct n as [|n]; simpl; [vm_compute; reflexivity|].
  destruct n as [|n]; simpl; [vm_compute; reflexivity|].
  lia.
Qed.

Lemma digit2ascii_ge10 :
  forall n, 10 <= n ->
    digit2ascii n = ascii_of_nat (n - 10 + nat_of_ascii "A"%char).
Proof.
  intros n H.
  destruct n as [|n]; simpl; [lia|].
  destruct n as [|n]; simpl; [lia|].
  destruct n as [|n]; simpl; [lia|].
  destruct n as [|n]; simpl; [lia|].
  destruct n as [|n]; simpl; [lia|].
  destruct n as [|n]; simpl; [lia|].
  destruct n as [|n]; simpl; [lia|].
  destruct n as [|n]; simpl; [lia|].
  destruct n as [|n]; simpl; [lia|].
  destruct n as [|n]; simpl; [lia|].
  reflexivity.
Qed.

Lemma digit2ascii_lt10_code :
  forall n, n < 10 ->
    nat_of_ascii (digit2ascii n) = nat_of_ascii "0"%char + n.
Proof.
  intros n H.
  rewrite digit2ascii_lt10 by exact H.
  apply nat_ascii_embedding.
  rewrite nat_of_ascii_0.
  lia.
Qed.

Lemma digit2ascii_ge10_code_bounded :
  forall n, 10 <= n < 201 ->
    nat_of_ascii (digit2ascii n) = n - 10 + nat_of_ascii "A"%char.
Proof.
  intros n [H10 H201].
  rewrite digit2ascii_ge10 by exact H10.
  apply nat_ascii_embedding.
  rewrite nat_of_ascii_A.
  lia.
Qed.

Lemma digit2ascii_ge10_code :
  forall n, 10 <= n < 36 ->
    nat_of_ascii (digit2ascii n) = n - 10 + nat_of_ascii "A"%char.
Proof.
  intros n H.
  apply digit2ascii_ge10_code_bounded.
  lia.
Qed.

Lemma digit2ascii_lt10_bounds :
  forall n, n < 10 ->
    nat_of_ascii "0"%char <= nat_of_ascii (digit2ascii n) <= nat_of_ascii "9"%char.
Proof.
  intros n H.
  rewrite digit2ascii_lt10_code by exact H.
  rewrite nat_of_ascii_0, nat_of_ascii_9.
  lia.
Qed.

Lemma digit2ascii_ge10_bounds :
  forall n, 10 <= n < 36 ->
    nat_of_ascii "A"%char <= nat_of_ascii (digit2ascii n) <= nat_of_ascii "Z"%char.
Proof.
  intros n H.
  rewrite digit2ascii_ge10_code by exact H.
  rewrite nat_of_ascii_A, nat_of_ascii_Z.
  lia.
Qed.

Lemma digit2ascii_digit_letter_disjoint :
  forall m n, m < 10 -> 10 <= n < 36 -> digit2ascii m <> digit2ascii n.
Proof.
  intros m n Hm Hn Heq.
  pose proof (digit2ascii_lt10_bounds m Hm) as HmB.
  pose proof (digit2ascii_ge10_bounds n Hn) as HnB.
  rewrite Heq in HmB.
  rewrite nat_of_ascii_9 in HmB.
  rewrite nat_of_ascii_A in HnB.
  lia.
Qed.

Lemma digit2ascii_letter_digit_disjoint :
  forall m n, 10 <= m < 36 -> n < 10 -> digit2ascii m <> digit2ascii n.
Proof.
  intros m n Hm Hn Heq.
  exact (digit2ascii_digit_letter_disjoint n m Hn Hm (eq_sym Heq)).
Qed.

Lemma digit2ascii_injective_lt36 :
  forall m n, m < 36 -> n < 36 ->
    digit2ascii m = digit2ascii n -> m = n.
Proof.
  intros m n Hm Hn Heq.
  assert (m < 10 \/ 10 <= m) as Hm' by lia.
  assert (n < 10 \/ 10 <= n) as Hn' by lia.
  destruct Hm' as [Hm_small | Hm_big];
  destruct Hn' as [Hn_small | Hn_big].
  - pose proof (digit2ascii_lt10_code m Hm_small) as Hcm.
    pose proof (digit2ascii_lt10_code n Hn_small) as Hcn.
    rewrite Heq in Hcm.
    rewrite Hcn in Hcm.
    lia.
  - exfalso.
    exact (digit2ascii_digit_letter_disjoint m n Hm_small (conj Hn_big Hn) Heq).
  - exfalso.
    exact (digit2ascii_letter_digit_disjoint m n (conj Hm_big Hm) Hn_small Heq).
  - pose proof (digit2ascii_ge10_code m (conj Hm_big Hm)) as Hcm.
    pose proof (digit2ascii_ge10_code n (conj Hn_big Hn)) as Hcn.
    rewrite Heq in Hcm.
    rewrite Hcn in Hcm.
    lia.
Qed.


(* Extracted target lemma. *)
Lemma digit2ascii_injective_lt16 :
  forall m n, m < 16 -> n < 16 ->
    digit2ascii m = digit2ascii n -> m = n.
Proof.
  intros m n Hm Hn Heq.
  eapply digit2ascii_injective_lt36; eauto; lia.
Qed.

End CoqLoad_68d8d3d22b1e.
