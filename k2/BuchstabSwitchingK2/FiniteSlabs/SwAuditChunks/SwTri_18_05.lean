import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk18

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_30 : (checkCellSlice inv128Val 18 2 32 ((chunk18.certs.drop 30).take 1) [] && checkCellF1Slice inv128Val 18 2 32 ((chunk18.certs.drop 30).take 1) && checkCellF1RoundedSlice inv128Val 18 2 32 ((chunk18.certs.drop 30).take 1)) = true := by decide +kernel
theorem swCC_18_30 : ∀ c ∈ ((chunk18.certs.drop 30).take 1), CellCheckValid inv128Val 18 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 31) ⟨64, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_30).1).1
theorem swF1_18_30 : ∀ c ∈ ((chunk18.certs.drop 30).take 1), CellSmoothedF1Valid inv128Val 18 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 31) ⟨64, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_30).1).2
theorem swF1R_18_30 : ∀ c ∈ ((chunk18.certs.drop 30).take 1), CellSmoothedF1RoundedValid inv128Val 18 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 31) ⟨64, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_30).2

private theorem t_31 : (checkCellSlice inv128Val 18 2 16 ((chunk18.certs.drop 31).take 1) [] && checkCellF1Slice inv128Val 18 2 16 ((chunk18.certs.drop 31).take 1) && checkCellF1RoundedSlice inv128Val 18 2 16 ((chunk18.certs.drop 31).take 1)) = true := by decide +kernel
theorem swCC_18_31 : ∀ c ∈ ((chunk18.certs.drop 31).take 1), CellCheckValid inv128Val 18 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 15) ⟨64, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_31).1).1
theorem swF1_18_31 : ∀ c ∈ ((chunk18.certs.drop 31).take 1), CellSmoothedF1Valid inv128Val 18 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 15) ⟨64, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_31).1).2
theorem swF1R_18_31 : ∀ c ∈ ((chunk18.certs.drop 31).take 1), CellSmoothedF1RoundedValid inv128Val 18 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 15) ⟨64, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_31).2

private theorem t_32 : (checkCellSlice inv128Val 18 2 16 ((chunk18.certs.drop 32).take 1) [] && checkCellF1Slice inv128Val 18 2 16 ((chunk18.certs.drop 32).take 1) && checkCellF1RoundedSlice inv128Val 18 2 16 ((chunk18.certs.drop 32).take 1)) = true := by decide +kernel
theorem swCC_18_32 : ∀ c ∈ ((chunk18.certs.drop 32).take 1), CellCheckValid inv128Val 18 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 15) ⟨64, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_32).1).1
theorem swF1_18_32 : ∀ c ∈ ((chunk18.certs.drop 32).take 1), CellSmoothedF1Valid inv128Val 18 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 15) ⟨64, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_32).1).2
theorem swF1R_18_32 : ∀ c ∈ ((chunk18.certs.drop 32).take 1), CellSmoothedF1RoundedValid inv128Val 18 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 15) ⟨64, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_32).2

private theorem t_33 : (checkCellSlice inv128Val 18 2 16 ((chunk18.certs.drop 33).take 1) [] && checkCellF1Slice inv128Val 18 2 16 ((chunk18.certs.drop 33).take 1) && checkCellF1RoundedSlice inv128Val 18 2 16 ((chunk18.certs.drop 33).take 1)) = true := by decide +kernel
theorem swCC_18_33 : ∀ c ∈ ((chunk18.certs.drop 33).take 1), CellCheckValid inv128Val 18 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 15) ⟨64, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_33).1).1
theorem swF1_18_33 : ∀ c ∈ ((chunk18.certs.drop 33).take 1), CellSmoothedF1Valid inv128Val 18 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 15) ⟨64, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_33).1).2
theorem swF1R_18_33 : ∀ c ∈ ((chunk18.certs.drop 33).take 1), CellSmoothedF1RoundedValid inv128Val 18 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 15) ⟨64, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_33).2

private theorem t_34 : (checkCellSlice inv128Val 18 1 2 ((chunk18.certs.drop 34).take 1) [] && checkCellF1Slice inv128Val 18 1 2 ((chunk18.certs.drop 34).take 1) && checkCellF1RoundedSlice inv128Val 18 1 2 ((chunk18.certs.drop 34).take 1)) = true := by decide +kernel
theorem swCC_18_34 : ∀ c ∈ ((chunk18.certs.drop 34).take 1), CellCheckValid inv128Val 18 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_34).1).1
theorem swF1_18_34 : ∀ c ∈ ((chunk18.certs.drop 34).take 1), CellSmoothedF1Valid inv128Val 18 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_34).1).2
theorem swF1R_18_34 : ∀ c ∈ ((chunk18.certs.drop 34).take 1), CellSmoothedF1RoundedValid inv128Val 18 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp t_34).2

private theorem t_35 : (checkCellSlice inv128Val 18 1 2 ((chunk18.certs.drop 35).take 1) [] && checkCellF1Slice inv128Val 18 1 2 ((chunk18.certs.drop 35).take 1) && checkCellF1RoundedSlice inv128Val 18 1 2 ((chunk18.certs.drop 35).take 1)) = true := by decide +kernel
theorem swCC_18_35 : ∀ c ∈ ((chunk18.certs.drop 35).take 1), CellCheckValid inv128Val 18 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_35).1).1
theorem swF1_18_35 : ∀ c ∈ ((chunk18.certs.drop 35).take 1), CellSmoothedF1Valid inv128Val 18 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_35).1).2
theorem swF1R_18_35 : ∀ c ∈ ((chunk18.certs.drop 35).take 1), CellSmoothedF1RoundedValid inv128Val 18 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 0) (Nat.zero_lt_succ 1) ⟨128, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp t_35).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
