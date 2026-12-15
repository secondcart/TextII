import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 31
Title "無限降下：列の値全体の内部に先行元が存在する"

Introduction "無限降下：列の値全体の内部に先行元が存在する。どの仮定が必要かを確認しながら証明しましょう。"

/-- 無限降下：列の値全体の内部に先行元が存在する。 -/
Statement {U : Type*} (E : U → U → Prop) (s : ℕ → U) (hStep : ∀ n : ℕ, E (s (n + 1)) (s n)) (X : U) (hX : ∀ z : U, E z X ↔ ∃ n : ℕ, z = s n) : ∀ x : U, E x X → ∃ y : U, E y X ∧ E y x := by
  Hint "値全体 X の任意の元 x を取ります。"
  intro x hx
  Hint "x が列の第 n 項に等しいことを得ます。"
  rcases (hX x).mp hx with ⟨n, hn⟩
  Hint "次の項を先行元として選びます。"
  refine ⟨s (n + 1), ?_, ?_⟩
  Hint "次の項も X に属します。"
  exact (hX (s (n + 1))).mpr ⟨n + 1, rfl⟩
  Hint "x を第 n 項に書き換えます。"
  rw [hn]
  Hint "列が所属関係で下り続けるという仮定を使います。"
  exact hStep n


Conclusion "無限降下：列の値全体の内部に先行元が存在するを証明できました。"
