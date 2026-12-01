import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk03

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_30 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 30).take 1) ((missIds_03.drop 30).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 30).take 1)) = true := by decide +kernel
theorem swCC_03_30 : ∀ c ∈ ((chunk03.certs.drop 30).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_30).1
theorem swF1R_03_30 : ∀ c ∈ ((chunk03.certs.drop 30).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_30).2

private theorem t_31 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 31).take 1) ((missIds_03.drop 31).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 31).take 1)) = true := by decide +kernel
theorem swCC_03_31 : ∀ c ∈ ((chunk03.certs.drop 31).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_31).1
theorem swF1R_03_31 : ∀ c ∈ ((chunk03.certs.drop 31).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_31).2

private theorem t_32 : (checkCellSlice inv128Val 3 64 32 ((chunk03.certs.drop 32).take 1) ((missIds_03.drop 32).take 1) && checkCellF1RoundedSlice inv128Val 3 64 32 ((chunk03.certs.drop 32).take 1)) = true := by decide +kernel
theorem swCC_03_32 : ∀ c ∈ ((chunk03.certs.drop 32).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_32).1
theorem swF1R_03_32 : ∀ c ∈ ((chunk03.certs.drop 32).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_32).2

private theorem t_33 : (checkCellSlice inv128Val 3 64 32 ((chunk03.certs.drop 33).take 1) ((missIds_03.drop 33).take 1) && checkCellF1RoundedSlice inv128Val 3 64 32 ((chunk03.certs.drop 33).take 1)) = true := by decide +kernel
theorem swCC_03_33 : ∀ c ∈ ((chunk03.certs.drop 33).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_33).1
theorem swF1R_03_33 : ∀ c ∈ ((chunk03.certs.drop 33).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_33).2

private theorem t_34 : (checkCellSlice inv128Val 3 64 32 ((chunk03.certs.drop 34).take 1) ((missIds_03.drop 34).take 1) && checkCellF1RoundedSlice inv128Val 3 64 32 ((chunk03.certs.drop 34).take 1)) = true := by decide +kernel
theorem swCC_03_34 : ∀ c ∈ ((chunk03.certs.drop 34).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_34).1
theorem swF1R_03_34 : ∀ c ∈ ((chunk03.certs.drop 34).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_34).2

private theorem t_35 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 35).take 1) ((missIds_03.drop 35).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 35).take 1)) = true := by decide +kernel
theorem swCC_03_35 : ∀ c ∈ ((chunk03.certs.drop 35).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_35).1
theorem swF1R_03_35 : ∀ c ∈ ((chunk03.certs.drop 35).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_35).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
