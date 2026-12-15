import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 32
Title "演習28.9：Russellの逆理を二つの場合に分ける"

Introduction "抽象的な所属関係 E を使います。Cantorの定理では全射性を否定し、ここでは対象の存在を否定します。"

/-- 演習28.9：Russellの逆理を二つの場合に分ける。 -/
Statement {U : Type*} (E : U → U → Prop) : ¬ ∃ R : U, ∀ x : U, E x R ↔ ¬ E x x := by
  Hint "そのような対象が存在すると仮定します。"
  intro h
  Hint "対象と所属条件を取り出します。"
  rcases h with ⟨R, hR⟩
  Hint "自身を代入します。"
  have hself : E R R ↔ ¬ E R R := hR R
  Hint "自己所属するかどうかで場合分けします。"
  by_cases hmem : E R R
  Hint "順方向から非所属が得られます。"
  have hn : ¬ E R R := hself.mp hmem
  Hint "所属と非所属が矛盾します。"
  exact hn hmem
  Hint "逆方向から所属が得られます。"
  have hp : E R R := hself.mpr hmem
  Hint "非所属と矛盾します。"
  exact hmem hp

NewTheorem TextII.noPowerBijection

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。"
