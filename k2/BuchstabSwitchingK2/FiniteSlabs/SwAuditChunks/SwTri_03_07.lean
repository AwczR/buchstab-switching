import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk03

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_42 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 42).take 1) ((missIds_03.drop 42).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 42).take 1)) = true := by decide +kernel
theorem swCC_03_42 : ∀ c ∈ ((chunk03.certs.drop 42).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_42).1
theorem swF1R_03_42 : ∀ c ∈ ((chunk03.certs.drop 42).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_42).2

private theorem t_43 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 43).take 1) ((missIds_03.drop 43).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 43).take 1)) = true := by decide +kernel
theorem swCC_03_43 : ∀ c ∈ ((chunk03.certs.drop 43).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_43).1
theorem swF1R_03_43 : ∀ c ∈ ((chunk03.certs.drop 43).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_43).2

private theorem t_44 : (checkCellSlice inv128Val 3 64 32 ((chunk03.certs.drop 44).take 1) ((missIds_03.drop 44).take 1) && checkCellF1RoundedSlice inv128Val 3 64 32 ((chunk03.certs.drop 44).take 1)) = true := by decide +kernel
theorem swCC_03_44 : ∀ c ∈ ((chunk03.certs.drop 44).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_44).1
theorem swF1R_03_44 : ∀ c ∈ ((chunk03.certs.drop 44).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_44).2

private theorem t_45 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 45).take 1) ((missIds_03.drop 45).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 45).take 1)) = true := by decide +kernel
theorem swCC_03_45 : ∀ c ∈ ((chunk03.certs.drop 45).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_45).1
theorem swF1R_03_45 : ∀ c ∈ ((chunk03.certs.drop 45).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_45).2

private theorem t_46 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 46).take 1) ((missIds_03.drop 46).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 46).take 1)) = true := by decide +kernel
theorem swCC_03_46 : ∀ c ∈ ((chunk03.certs.drop 46).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_46).1
theorem swF1R_03_46 : ∀ c ∈ ((chunk03.certs.drop 46).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_46).2

private theorem t_47 : (checkCellSlice inv128Val 3 64 32 ((chunk03.certs.drop 47).take 1) ((missIds_03.drop 47).take 1) && checkCellF1RoundedSlice inv128Val 3 64 32 ((chunk03.certs.drop 47).take 1)) = true := by decide +kernel
theorem swCC_03_47 : ∀ c ∈ ((chunk03.certs.drop 47).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_47).1
theorem swF1R_03_47 : ∀ c ∈ ((chunk03.certs.drop 47).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_47).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
