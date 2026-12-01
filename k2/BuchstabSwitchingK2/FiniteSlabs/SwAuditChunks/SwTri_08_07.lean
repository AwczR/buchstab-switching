import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk08

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_42 : (checkCellSlice inv128Val 8 32 16 ((chunk08.certs.drop 42).take 1) ((missIds_08.drop 42).take 1) && checkCellF1Slice inv128Val 8 32 16 ((chunk08.certs.drop 42).take 1) && checkCellF1RoundedSlice inv128Val 8 32 16 ((chunk08.certs.drop 42).take 1)) = true := by decide +kernel
theorem swCC_08_42 : ∀ c ∈ ((chunk08.certs.drop 42).take 1), CellCheckValid inv128Val 8 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_42).1).1
theorem swF1_08_42 : ∀ c ∈ ((chunk08.certs.drop 42).take 1), CellSmoothedF1Valid inv128Val 8 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_42).1).2
theorem swF1R_08_42 : ∀ c ∈ ((chunk08.certs.drop 42).take 1), CellSmoothedF1RoundedValid inv128Val 8 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_42).2

private theorem t_43 : (checkCellSlice inv128Val 8 32 16 ((chunk08.certs.drop 43).take 1) ((missIds_08.drop 43).take 1) && checkCellF1Slice inv128Val 8 32 16 ((chunk08.certs.drop 43).take 1) && checkCellF1RoundedSlice inv128Val 8 32 16 ((chunk08.certs.drop 43).take 1)) = true := by decide +kernel
theorem swCC_08_43 : ∀ c ∈ ((chunk08.certs.drop 43).take 1), CellCheckValid inv128Val 8 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_43).1).1
theorem swF1_08_43 : ∀ c ∈ ((chunk08.certs.drop 43).take 1), CellSmoothedF1Valid inv128Val 8 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_43).1).2
theorem swF1R_08_43 : ∀ c ∈ ((chunk08.certs.drop 43).take 1), CellSmoothedF1RoundedValid inv128Val 8 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_43).2

private theorem t_44 : (checkCellSlice inv128Val 8 32 16 ((chunk08.certs.drop 44).take 1) ((missIds_08.drop 44).take 1) && checkCellF1Slice inv128Val 8 32 16 ((chunk08.certs.drop 44).take 1) && checkCellF1RoundedSlice inv128Val 8 32 16 ((chunk08.certs.drop 44).take 1)) = true := by decide +kernel
theorem swCC_08_44 : ∀ c ∈ ((chunk08.certs.drop 44).take 1), CellCheckValid inv128Val 8 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_44).1).1
theorem swF1_08_44 : ∀ c ∈ ((chunk08.certs.drop 44).take 1), CellSmoothedF1Valid inv128Val 8 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_44).1).2
theorem swF1R_08_44 : ∀ c ∈ ((chunk08.certs.drop 44).take 1), CellSmoothedF1RoundedValid inv128Val 8 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_44).2

private theorem t_45 : (checkCellSlice inv128Val 8 32 16 ((chunk08.certs.drop 45).take 1) ((missIds_08.drop 45).take 1) && checkCellF1Slice inv128Val 8 32 16 ((chunk08.certs.drop 45).take 1) && checkCellF1RoundedSlice inv128Val 8 32 16 ((chunk08.certs.drop 45).take 1)) = true := by decide +kernel
theorem swCC_08_45 : ∀ c ∈ ((chunk08.certs.drop 45).take 1), CellCheckValid inv128Val 8 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_45).1).1
theorem swF1_08_45 : ∀ c ∈ ((chunk08.certs.drop 45).take 1), CellSmoothedF1Valid inv128Val 8 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_45).1).2
theorem swF1R_08_45 : ∀ c ∈ ((chunk08.certs.drop 45).take 1), CellSmoothedF1RoundedValid inv128Val 8 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_45).2

private theorem t_46 : (checkCellSlice inv128Val 8 32 16 ((chunk08.certs.drop 46).take 1) ((missIds_08.drop 46).take 1) && checkCellF1Slice inv128Val 8 32 16 ((chunk08.certs.drop 46).take 1) && checkCellF1RoundedSlice inv128Val 8 32 16 ((chunk08.certs.drop 46).take 1)) = true := by decide +kernel
theorem swCC_08_46 : ∀ c ∈ ((chunk08.certs.drop 46).take 1), CellCheckValid inv128Val 8 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_46).1).1
theorem swF1_08_46 : ∀ c ∈ ((chunk08.certs.drop 46).take 1), CellSmoothedF1Valid inv128Val 8 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_46).1).2
theorem swF1R_08_46 : ∀ c ∈ ((chunk08.certs.drop 46).take 1), CellSmoothedF1RoundedValid inv128Val 8 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_46).2

private theorem t_47 : (checkCellSlice inv128Val 8 32 16 ((chunk08.certs.drop 47).take 1) ((missIds_08.drop 47).take 1) && checkCellF1Slice inv128Val 8 32 16 ((chunk08.certs.drop 47).take 1) && checkCellF1RoundedSlice inv128Val 8 32 16 ((chunk08.certs.drop 47).take 1)) = true := by decide +kernel
theorem swCC_08_47 : ∀ c ∈ ((chunk08.certs.drop 47).take 1), CellCheckValid inv128Val 8 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_47).1).1
theorem swF1_08_47 : ∀ c ∈ ((chunk08.certs.drop 47).take 1), CellSmoothedF1Valid inv128Val 8 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_47).1).2
theorem swF1R_08_47 : ∀ c ∈ ((chunk08.certs.drop 47).take 1), CellSmoothedF1RoundedValid inv128Val 8 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 15) ⟨4, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_47).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
