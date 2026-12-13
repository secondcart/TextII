import Game.Topics.OrderRelations

World "OrderRelations"
Level 11
Title "全順序では極大元が最大元になる"

Introduction "半順序一般では逆は成り立ちません。比較可能性がどこで必要なのか確認します。"

/-- 全順序では極大元が最大元になる。表示された命題を証明してください。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hR : TextII.IsPartialRel R) (ht : TextII.IsTotalRel R) (hm : TextII.MaximalIn R B m) : TextII.GreatestIn R B m := by
  Hint "任意の二元の等号で場合分けできるようにします。"
  classical
  Hint "所属は極大元の仮定から得られます。"
  refine ⟨hm.1, ?_⟩
  Hint "集合の任意の元 b を取ります。"
  intro b hb
  Hint "比較可能性から二方向に場合分けします。"
  rcases ht b m with hbm | hmb
  Hint "b が m 以下ならそのまま成立します。"
  exact hbm
  Hint "逆向きの場合は等号の成立・不成立を調べます。"
  by_cases heq : m = b
  Hint "等しい場合には b を m に置き換えます。"
  subst b
  Hint "反射性を利用します。"
  exact hR.1 m
  Hint "等しくない場合は極大性と矛盾することを示します。"
  exfalso
  Hint "真に大きい元 b の存在は極大性に反します。"
  exact hm.2 ⟨b, hb, hmb, heq⟩

NewTheorem TextII.leastMinimal

Conclusion "全順序では最大元と極大元が一致します。"
