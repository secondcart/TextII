import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 32
Title "発展：値全体の存在を仮定した無限降下の排除"

Introduction "抽象的な E では、関数 s を与えただけで値全体が対象 X になるとは限りません。ここでは hRange を別途仮定し、置換から導出したとは主張しません。"

/-- 発展：値全体の存在を仮定した無限降下の排除。 -/
Statement {U : Type*} (E : U → U → Prop) (hFound : TextII.FoundationAxiom E) (s : ℕ → U) (hStep : ∀ n : ℕ, E (s (n + 1)) (s n)) (hRange : ∃ X : U, ∀ z : U, E z X ↔ ∃ n : ℕ, z = s n) : False := by
  Hint "列の値全体を表す対象 X を取り出します。"
  rcases hRange with ⟨X, hX⟩
  Hint "第0項が X に属することを証明します。"
  have hs0 : E (s 0) X := (hX (s 0)).mpr ⟨0, rfl⟩
  Hint "前問から、すべての元に X 内の先行元があると分かります。"
  have hp : ∀ x : U, E x X → ∃ y : U, E y X ∧ E y x := TextII.descendingRangePred E s hStep X hX
  Hint "非空性と先行元の条件は正則性に矛盾します。"
  exact TextII.foundationNoInternalPred E hFound X ⟨s 0, hs0⟩ hp

NewTheorem TextII.descendingRangePred TextII.foundationNoInternalPred

Conclusion "発展：値全体の存在を仮定した無限降下の排除を証明できました。"
