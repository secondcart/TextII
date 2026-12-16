import Game.Topics.OrderRelations

World "OrderRelations"
Level 11
Title "全順序では極大元が最大元になる"

Introduction "半順序一般では逆は成り立ちません。比較可能性がどこで必要なのか確認します。"

/-- 全順序では極大元が最大元になる。表示された命題を証明してください。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hR : TextII.IsPartialRel R) (ht : TextII.IsTotalRel R) (hm : TextII.MaximalIn R B m) : TextII.GreatestIn R B m := by
  Hint "任意の二元の等号で場合分けできるようにします。"
  Hint (hidden := true) "入力例：`classical`。変数名は画面に合わせてください。"
  classical
  Hint "所属は極大元の仮定から得られます。"
  Hint (hidden := true) "入力例：`refine ⟨hm.1, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨hm.1, ?_⟩
  Hint "集合の任意の元 b を取ります。"
  Hint (hidden := true) "入力例：`intro b hb`。変数名は画面に合わせてください。"
  intro b hb
  Hint "比較可能性から二方向に場合分けします。"
  Hint (hidden := true) "入力例：`rcases ht b m with hbm | hmb`。変数名は画面に合わせてください。"
  rcases ht b m with hbm | hmb
  Hint "b が m 以下ならそのまま成立します。"
  Hint (hidden := true) "入力例：`exact hbm`。変数名は画面に合わせてください。"
  exact hbm
  Hint (strict := true) "逆向きの場合は等号の成立・不成立を調べます。"
  Hint (hidden := true) "入力例：`by_cases heq : m = b`。変数名は画面に合わせてください。"
  by_cases heq : m = b
  Hint "等しい場合には b を m に置き換えます。"
  Hint (hidden := true) "入力例：`subst b`。変数名は画面に合わせてください。"
  subst b
  Hint "反射性を利用します。"
  Hint (hidden := true) "入力例：`exact hR.1 m`。変数名は画面に合わせてください。"
  exact hR.1 m
  Hint "等しくない場合は極大性と矛盾することを示します。"
  Hint (hidden := true) "入力例：`exfalso`。変数名は画面に合わせてください。"
  exfalso
  Hint "真に大きい元 b の存在は極大性に反します。"
  Hint (hidden := true) "入力例：`exact hm.2 ⟨b, hb, hmb, heq⟩`。変数名は画面に合わせてください。"
  exact hm.2 ⟨b, hb, hmb, heq⟩

NewTheorem TextII.leastMinimal

Conclusion "全順序では最大元と極大元が一致します。\n\n### 証明の流れとLeanの対応\n1. 古典論理の決定可能性を利用できるようにする。 任意の二元の等号で場合分けできるようにします。 Lean：`classical`\n2. 現在のゴールに対応する証明操作を行う。 所属は極大元の仮定から得られます。 Lean：`refine ⟨hm.1, ?_⟩`\n3. 仮定を置くか、任意の対象を固定する。 集合の任意の元 b を取ります。 Lean：`intro b hb`\n4. 仮定を分解し、必要な証人や条件を取り出す。 比較可能性から二方向に場合分けします。 Lean：`rcases ht b m with hbm | hmb`\n5. 得られた証明を現在の結論に適用する。 b が m 以下ならそのまま成立します。 Lean：`exact hbm`\n6. 命題の真偽で場合分けする。 逆向きの場合は等号の成立・不成立を調べます。 Lean：`by_cases heq : m = b`\n7. 等しい対象を置き換える。 等しい場合には b を m に置き換えます。 Lean：`subst b`\n8. 得られた証明を現在の結論に適用する。 反射性を利用します。 Lean：`exact hR.1 m`\n9. 現在のゴールに対応する証明操作を行う。 等しくない場合は極大性と矛盾することを示します。 Lean：`exfalso`\n10. 得られた証明を現在の結論に適用する。 真に大きい元 b の存在は極大性に反します。 Lean：`exact hm.2 ⟨b, hb, hmb, heq⟩`"
