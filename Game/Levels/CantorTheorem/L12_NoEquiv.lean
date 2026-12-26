import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 12
Title "冪集合との全単射は存在しない"

Introduction "
第11問の不等式で、等号が成り立つ可能性を調べます。全単射があるとしたら、どの性質が第8問と両立しませんか。
"

/-- 冪集合との全単射は存在しない。 -/
Statement (α : Type*) : ¬ Nonempty (α ≃ Set α) := by
  Hint "全単射の型 に元があると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "{h} から全単射を一つ取り出して、写像として使えるようにします。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨e⟩`"
  rcases h with ⟨e⟩
  Hint "全単射 {e} の全射性は、第8問の「冪集合への全射は存在しない」という結論に矛盾します。"
  Hint (hidden := true) "入力例　`exact TextII.cantorNoSurj {e} {e}.surjective`"
  exact TextII.cantorNoSurj e e.surjective

NewTheorem TextII.cantorNoSurj

Conclusion "
### 証明を振り返る
`e : α ≃ Set α` はどの部分集合にも届くので、`e.surjective` が得られます。第8問はこの全射性を否定します。したがって二つの型は同じ濃度になりません。
"
