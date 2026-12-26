import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 32
Title "値全体が集合になる降下列を排除する"

Introduction "
第31問の `X` が存在すれば、第30問を使うためにあと何が必要でしょうか。

列の値全体を表す対象の存在は `hRange` として仮定します。ここでは、その存在を置換から導いたとは主張しません。
"

/-- 値全体が集合になる降下列を排除する。 -/
Statement {U : Type*} (E : U → U → Prop) (hFound : TextII.FoundationAxiom E) (s : ℕ → U) (hStep : ∀ n : ℕ, E (s (n + 1)) (s n)) (hRange : ∃ X : U, ∀ z : U, E z X ↔ ∃ n : ℕ, z = s n) : False := by
  Hint "`{hRange}` から値全体とその所属条件を得ます。"
  Hint (hidden := true) "入力例　`rcases {hRange} with ⟨X, hX⟩`"
  rcases hRange with ⟨X, hX⟩
  Hint (strict := true) "列には必ず最初の項があります。それが `{X}` に入るという証明を用意します。"
  Hint (hidden := true) (strict := true) "入力例　`have hs0 : {E} ({s} 0) {X} := ({hX} ({s} 0)).mpr ⟨0, rfl⟩`"
  have hs0 : E (s 0) X := (hX (s 0)).mpr ⟨0, rfl⟩
  Hint (strict := true) "第31問を使い、`{X}` の中で一段下りられることを全称命題にまとめましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : ∀ x : {U}, {E} x {X} → ∃ y : {U}, {E} y {X} ∧ {E} y x := TextII.descendingRangePred {E} {s} {hStep} {X} {hX}`"
  have hp : ∀ x : U, E x X → ∃ y : U, E y X ∧ E y x := TextII.descendingRangePred E s hStep X hX
  Hint "第30問に非空性と内部で一段下りられる条件を渡します。"
  Hint (hidden := true) "入力例　`exact TextII.foundationNoInternalPred {E} {hFound} {X} ⟨{s} 0, {hs0}⟩ {hp}`"
  exact TextII.foundationNoInternalPred E hFound X ⟨s 0, hs0⟩ hp

NewTheorem TextII.noDescendingWithRange
DisabledTheorem TextII.noDescendingWithRange

Conclusion "
### 証明を振り返る
最初の項 `s 0` が入るので `X` は空ではありません。第31問により `X` のどの元からでも内部で一段下りられます。第30問と矛盾するため、正則性のもとでは値全体が一つの対象になる降下列はありません。
"
