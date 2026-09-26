(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_6_theories_Data_Char.v
   Target lemma: chr_newline_neq_digit2ascii_lt16
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e1e45d7292e3.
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

Lemma nat_of_ascii_chr_newline :
  nat_of_ascii chr_newline = 10.
Proof.
  vm_compute.
  reflexivity.
Qed.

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

Lemma digit2ascii_lt36_classification :
  forall n, n < 36 ->
    (nat_of_ascii "0"%char <= nat_of_ascii (digit2ascii n) <= nat_of_ascii "9"%char) \/
    (nat_of_ascii "A"%char <= nat_of_ascii (digit2ascii n) <= nat_of_ascii "Z"%char).
Proof.
  intros n H.
  assert (n < 10 \/ 10 <= n) as [Hlt | Hge] by lia.
  - left.
    apply digit2ascii_lt10_bounds.
    exact Hlt.
  - right.
    apply digit2ascii_ge10_bounds.
    lia.
Qed.

Lemma digit2ascii_lt36_bounds :
  forall n, n < 36 ->
    nat_of_ascii "0"%char <= nat_of_ascii (digit2ascii n) <= nat_of_ascii "Z"%char.
Proof.
  intros n H.
  rewrite nat_of_ascii_0, nat_of_ascii_Z.
  destruct (digit2ascii_lt36_classification n H) as [Hd | Ha].
  - rewrite nat_of_ascii_0, nat_of_ascii_9 in Hd.
    lia.
  - rewrite nat_of_ascii_A, nat_of_ascii_Z in Ha.
    lia.
Qed.

Lemma digit2ascii_lt36_printable :
  forall n, n < 36 ->
    32 <= nat_of_ascii (digit2ascii n) < 127.
Proof.
  intros n H.
  pose proof (digit2ascii_lt36_bounds n H) as Hb.
  rewrite nat_of_ascii_0, nat_of_ascii_Z in Hb.
  lia.
Qed.

Lemma digit2ascii_lt36_not_newline :
  forall n, n < 36 -> digit2ascii n <> chr_newline.
Proof.
  intros n H Heq.
  pose proof (digit2ascii_lt36_printable n H) as Hp.
  rewrite Heq in Hp.
  rewrite nat_of_ascii_chr_newline in Hp.
  lia.
Qed.

Lemma digit2ascii_lt16_not_newline :
  forall n, n < 16 -> digit2ascii n <> chr_newline.
Proof.
  intros n H.
  apply digit2ascii_lt36_not_newline.
  lia.
Qed.


(* Extracted target lemma. *)
Lemma chr_newline_neq_digit2ascii_lt16 :
  forall n, n < 16 -> chr_newline <> digit2ascii n.
Proof.
  intros n H Heq.
  apply (digit2ascii_lt16_not_newline n H).
  symmetry.
  exact Heq.
Qed.

End CoqLoad_e1e45d7292e3.
