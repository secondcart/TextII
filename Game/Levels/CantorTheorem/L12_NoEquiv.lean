import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 12
Title "冪集合との全単射は存在しない"

Introduction "
a を一点集合 {a} に送れば元を失わずに冪集合へ移せます。全射を否定する対角線論法と組み合わせて濃度を比べましょう。

否定の中身を仮定したとき、どの事実と両立しなくなるかを探してください。
"

/-- 冪集合との全単射は存在しない。 -/
Statement (α : Type*) : ¬ Nonempty (α ≃ Set α) := by
  Hint (strict := true) "全単射が存在すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "Nonempty の証明から全単射 e を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨e⟩`"
  rcases h with ⟨e⟩
  Hint (strict := true) "全単射は全射なので、この性質の前半に矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.cantorNoSurj {e} {e}.surjective`"
  exact TextII.cantorNoSurj e e.surjective

NewTheorem TextII.cantorNoSurj

Conclusion "
### 証明を振り返る
全単射があれば、特にすべての部分集合を出力する全射になります。対角集合が必ず像から漏れるので、そのような全単射は存在しません。
"
