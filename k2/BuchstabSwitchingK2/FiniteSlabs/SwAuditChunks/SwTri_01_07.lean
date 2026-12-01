import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk01

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_42 : (checkCellSlice inv128Val 1 64 128 ((chunk01.certs.drop 42).take 1) ((missIds_01.drop 42).take 1) && checkCellF1RoundedSlice inv128Val 1 64 128 ((chunk01.certs.drop 42).take 1)) = true := by decide +kernel
theorem swCC_01_42 : ∀ c ∈ ((chunk01.certs.drop 42).take 1), CellCheckValid inv128Val 1 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ ((Bool.and_eq_true _ _).mp t_42).1
theorem swF1R_01_42 : ∀ c ∈ ((chunk01.certs.drop 42).take 1), CellSmoothedF1RoundedValid inv128Val 1 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 127) ⟨2, rfl⟩ ⟨1, rfl⟩ ((Bool.and_eq_true _ _).mp t_42).2

private theorem t_43 : (checkCellSlice inv128Val 1 64 64 ((chunk01.certs.drop 43).take 1) ((missIds_01.drop 43).take 1) && checkCellF1RoundedSlice inv128Val 1 64 64 ((chunk01.certs.drop 43).take 1)) = true := by decide +kernel
theorem swCC_01_43 : ∀ c ∈ ((chunk01.certs.drop 43).take 1), CellCheckValid inv128Val 1 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 63) ⟨2, rfl⟩ ⟨2, rfl⟩ ((Bool.and_eq_true _ _).mp t_43).1
theorem swF1R_01_43 : ∀ c ∈ ((chunk01.certs.drop 43).take 1), CellSmoothedF1RoundedValid inv128Val 1 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 63) ⟨2, rfl⟩ ⟨2, rfl⟩ ((Bool.and_eq_true _ _).mp t_43).2

private theorem t_44 : (checkCellSlice inv128Val 1 64 64 ((chunk01.certs.drop 44).take 1) ((missIds_01.drop 44).take 1) && checkCellF1RoundedSlice inv128Val 1 64 64 ((chunk01.certs.drop 44).take 1)) = true := by decide +kernel
theorem swCC_01_44 : ∀ c ∈ ((chunk01.certs.drop 44).take 1), CellCheckValid inv128Val 1 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 63) ⟨2, rfl⟩ ⟨2, rfl⟩ ((Bool.and_eq_true _ _).mp t_44).1
theorem swF1R_01_44 : ∀ c ∈ ((chunk01.certs.drop 44).take 1), CellSmoothedF1RoundedValid inv128Val 1 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 63) ⟨2, rfl⟩ ⟨2, rfl⟩ ((Bool.and_eq_true _ _).mp t_44).2

private theorem t_45 : (checkCellSlice inv128Val 1 32 64 ((chunk01.certs.drop 45).take 1) ((missIds_01.drop 45).take 1) && checkCellF1RoundedSlice inv128Val 1 32 64 ((chunk01.certs.drop 45).take 1)) = true := by decide +kernel
theorem swCC_01_45 : ∀ c ∈ ((chunk01.certs.drop 45).take 1), CellCheckValid inv128Val 1 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 63) ⟨4, rfl⟩ ⟨2, rfl⟩ ((Bool.and_eq_true _ _).mp t_45).1
theorem swF1R_01_45 : ∀ c ∈ ((chunk01.certs.drop 45).take 1), CellSmoothedF1RoundedValid inv128Val 1 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 63) ⟨4, rfl⟩ ⟨2, rfl⟩ ((Bool.and_eq_true _ _).mp t_45).2

private theorem t_46 : (checkCellSlice inv128Val 1 32 64 ((chunk01.certs.drop 46).take 1) ((missIds_01.drop 46).take 1) && checkCellF1RoundedSlice inv128Val 1 32 64 ((chunk01.certs.drop 46).take 1)) = true := by decide +kernel
theorem swCC_01_46 : ∀ c ∈ ((chunk01.certs.drop 46).take 1), CellCheckValid inv128Val 1 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 63) ⟨4, rfl⟩ ⟨2, rfl⟩ ((Bool.and_eq_true _ _).mp t_46).1
theorem swF1R_01_46 : ∀ c ∈ ((chunk01.certs.drop 46).take 1), CellSmoothedF1RoundedValid inv128Val 1 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 63) ⟨4, rfl⟩ ⟨2, rfl⟩ ((Bool.and_eq_true _ _).mp t_46).2

private theorem t_47 : (checkCellSlice inv128Val 1 32 64 ((chunk01.certs.drop 47).take 1) ((missIds_01.drop 47).take 1) && checkCellF1RoundedSlice inv128Val 1 32 64 ((chunk01.certs.drop 47).take 1)) = true := by decide +kernel
theorem swCC_01_47 : ∀ c ∈ ((chunk01.certs.drop 47).take 1), CellCheckValid inv128Val 1 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 63) ⟨4, rfl⟩ ⟨2, rfl⟩ ((Bool.and_eq_true _ _).mp t_47).1
theorem swF1R_01_47 : ∀ c ∈ ((chunk01.certs.drop 47).take 1), CellSmoothedF1RoundedValid inv128Val 1 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 63) ⟨4, rfl⟩ ⟨2, rfl⟩ ((Bool.and_eq_true _ _).mp t_47).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
