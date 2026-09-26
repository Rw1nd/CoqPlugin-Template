(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_60_theories_Data_Checked.v
   Target lemma: asOption_some_of_some
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d7c07818a966.
Require Import Coq.Init.Datatypes.

Require Import Coq.Bool.Bool.

Require Import Coq.Init.Specif.

Require Import ExtLib.Data.Checked.

Section Checked_Properties.

Context {T : Type}.

Context {F : T -> Type}.

Arguments Checked {T} {F} o.

Definition checked_payload (o : option T) (d : Checked o)
    : match o with
      | None => unit
      | Some v => F v
      end :=
    match d in Checked o
          return match o with
                 | None => unit
                 | Some v => F v
                 end
    with
    | Success _ pf => pf
    | Failure _ => tt
    end.

Definition payload_checked (o : option T)
    : (match o with
       | None => unit
       | Some v => F v
       end) -> Checked o :=
    match o return (match o with
                    | None => unit
                    | Some v => F v
                    end) -> Checked o with
    | None => fun _ => Failure F
    | Some v => fun pf => Success F pf
    end.

Definition checked_witness {v : T} (d : @Checked T F (Some v)) : F v :=
    checked_payload (Some v) d.

Definition checked_to_sigma_option (o : option T) (d : @Checked T F o)
    : option { v : T & F v } :=
    match d with
    | Success _ pf => Some (existT F _ pf)
    | Failure _ => None
    end.

Definition sigma_option_to_checked (x : option { v : T & F v })
    : { o : option T & Checked o } :=
    match x with
    | None => existT (fun o => Checked o) None (Failure F)
    | Some s =>
      match s with
      | existT _ v pf => existT (fun o => Checked o) (Some v) (Success F pf)
      end
    end.

Lemma payload_checked_inverse1 :
    forall (o : option T) (d : Checked o),
      payload_checked o (checked_payload o d) = d.
  Proof.
    intros o d.
    destruct d.
    - reflexivity.
    - reflexivity.
  Qed.

Lemma Success_checked_witness :
    forall (v : T) (d : @Checked T F (Some v)),
      Success F (checked_witness d) = d.
  Proof.
    intros v d.
    exact (payload_checked_inverse1 (Some v) d).
  Qed.

Lemma Checked_Some_eta :
    forall (v : T) (d : @Checked T F (Some v)),
      d = Success F (checked_witness d).
  Proof.
    intros v d.
    symmetry.
    apply Success_checked_witness.
  Qed.

Lemma asOption_checked_witness :
    forall (v : T) (d : @Checked T F (Some v)),
      @asOption T F (Some v) d = Some (checked_witness d).
  Proof.
    intros v d.
    rewrite (Checked_Some_eta v d).
    reflexivity.
  Qed.


(* Extracted target lemma. *)
Lemma asOption_some_of_some :
    forall (v : T) (d : @Checked T F (Some v)),
      exists pf : F v, @asOption T F (Some v) d = Some pf.
  Proof.
    intros v d.
    exists (checked_witness d).
    apply asOption_checked_witness.
  Qed.

End Checked_Properties.
End CoqLoad_d7c07818a966.
