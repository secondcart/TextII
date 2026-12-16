import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 32
Title "Russellの逆理を二つの場合に分ける"

Introduction "
抽象的な所属関係 E を使います。Cantorの定理では全射性を否定し、ここでは対象の存在を否定します。
"

/-- Russellの逆理を二つの場合に分ける。 -/
Statement {U : Type*} (E : U → U → Prop) : ¬ ∃ R : U, ∀ x : U, E x R ↔ ¬ E x x := by
  Hint (strict := true) "そのような対象が存在すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "対象と所属条件を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨R, hR⟩`"
  rcases h with ⟨R, hR⟩
  Hint (strict := true) "自身を代入します。途中で使う `{E} {R} {R} ↔ ¬{E} {R} {R}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hself : {E} {R} {R} ↔ ¬ {E} {R} {R} := {hR} {R}`"
  have hself : E R R ↔ ¬ E R R := hR R
  Hint (strict := true) "自己所属するかどうかで場合分けします。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hmem : {E} {R} {R}`"
  by_cases hmem : E R R
  Hint (strict := true) "順方向から非所属が得られます。途中で使う `¬{E} {R} {R}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hn : ¬ {E} {R} {R} := {hself}.mp {hmem}`"
  have hn : ¬ E R R := hself.mp hmem
  Hint (strict := true) "所属と非所属が矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hn} {hmem}`"
  exact hn hmem
  Hint (strict := true) "逆方向から所属が得られます。途中で使う `{E} {R} {R}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : {E} {R} {R} := {hself}.mpr {hmem}`"
  have hp : E R R := hself.mpr hmem
  -- 第6手と共通のヒント（変数名はゴールに合わせて表示）
  exact hmem hp

NewTheorem TextII.noPowerBijection

Conclusion "
### 紙の証明
条件を満たす R があるとし、自分自身に属するかで分ける。属すれば定義から属さない。属さなければ定義の逆向きから属する。両方の場合で矛盾するから R は存在しない。
"
