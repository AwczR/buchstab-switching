import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk03

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_36 : (checkCellSlice inv128Val 3 64 32 ((chunk03.certs.drop 36).take 1) ((missIds_03.drop 36).take 1) && checkCellF1RoundedSlice inv128Val 3 64 32 ((chunk03.certs.drop 36).take 1)) = true := by decide +kernel
theorem swCC_03_36 : ∀ c ∈ ((chunk03.certs.drop 36).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_36).1
theorem swF1R_03_36 : ∀ c ∈ ((chunk03.certs.drop 36).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_36).2

private theorem t_37 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 37).take 1) ((missIds_03.drop 37).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 37).take 1)) = true := by decide +kernel
theorem swCC_03_37 : ∀ c ∈ ((chunk03.certs.drop 37).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_37).1
theorem swF1R_03_37 : ∀ c ∈ ((chunk03.certs.drop 37).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_37).2

private theorem t_38 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 38).take 1) ((missIds_03.drop 38).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 38).take 1)) = true := by decide +kernel
theorem swCC_03_38 : ∀ c ∈ ((chunk03.certs.drop 38).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_38).1
theorem swF1R_03_38 : ∀ c ∈ ((chunk03.certs.drop 38).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_38).2

private theorem t_39 : (checkCellSlice inv128Val 3 64 32 ((chunk03.certs.drop 39).take 1) ((missIds_03.drop 39).take 1) && checkCellF1RoundedSlice inv128Val 3 64 32 ((chunk03.certs.drop 39).take 1)) = true := by decide +kernel
theorem swCC_03_39 : ∀ c ∈ ((chunk03.certs.drop 39).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_39).1
theorem swF1R_03_39 : ∀ c ∈ ((chunk03.certs.drop 39).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_39).2

private theorem t_40 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 40).take 1) ((missIds_03.drop 40).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 40).take 1)) = true := by decide +kernel
theorem swCC_03_40 : ∀ c ∈ ((chunk03.certs.drop 40).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_40).1
theorem swF1R_03_40 : ∀ c ∈ ((chunk03.certs.drop 40).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_40).2

private theorem t_41 : (checkCellSlice inv128Val 3 64 32 ((chunk03.certs.drop 41).take 1) ((missIds_03.drop 41).take 1) && checkCellF1RoundedSlice inv128Val 3 64 32 ((chunk03.certs.drop 41).take 1)) = true := by decide +kernel
theorem swCC_03_41 : ∀ c ∈ ((chunk03.certs.drop 41).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_41).1
theorem swF1R_03_41 : ∀ c ∈ ((chunk03.certs.drop 41).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_41).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
