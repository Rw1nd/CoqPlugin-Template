(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_6_theories_Data_Char.v
   Target lemma: digit2ascii_ge10_hex_bounds
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d487e187ac2a.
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

Lemma nat_of_ascii_A :
  nat_of_ascii "A"%char = 65.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma nat_of_ascii_F :
  nat_of_ascii "F"%char = 70.
Proof.
  vm_compute.
  reflexivity.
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


(* Extracted target lemma. *)
Lemma digit2ascii_ge10_hex_bounds :
  forall n, 10 <= n < 16 ->
    nat_of_ascii "A"%char <= nat_of_ascii (digit2ascii n) <= nat_of_ascii "F"%char.
Proof.
  intros n H.
  rewrite digit2ascii_ge10_code by lia.
  rewrite nat_of_ascii_A, nat_of_ascii_F.
  lia.
Qed.

End CoqLoad_d487e187ac2a.
