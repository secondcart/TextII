import Game.Topics.OrderRelations

World "OrderRelations"
Level 30
Title "開区間 (0,1) の上限は1"

Introduction "
1 は開区間 `(0, 1)` の外にあります。上限であることを示すのに、1 自身が区間に属する必要はあるでしょうか。

任意の上界 u について `1 ≤ u` を示すとき、`by_contra` でその否定を仮定します。この背理法で排中律を使い、第29問の点と上界の条件を突き合わせます。
"

/-- 開区間 (0,1) の上限は1。 -/
Statement : TextII.SupIn (fun a b : ℝ => a ≤ b) (Set.Ioo 0 1) 1 := by
  Hint "上界性と最小性に分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "区間内の任意の x を取ります。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint "{x} < 1 から {x} ≤ 1 が従います。"
  Hint (hidden := true) "入力例　`exact le_of_lt {hx}.2`"
  exact le_of_lt hx.2
  Hint "任意の上界 u を取ります。"
  Hint (hidden := true) "入力例　`intro u hu`"
  intro u hu
  Hint "1 ≤ {u} でないと仮定します。"
  Hint (hidden := true) "入力例　`by_contra h`"
  by_contra h
  Hint (strict := true) "第29問を使うため、上界 {u} について仮定した不等式の否定を、向きが逆の狭義不等式に直しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hu1 : {u} < 1 := lt_of_not_ge {h}`"
  have hu1 : u < 1 := lt_of_not_ge h
  Hint (strict := true) "区間内に {u} より大きな点を構成します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.intervalWitness {u} {hu1} with ⟨x, hx, hux⟩`"
  rcases TextII.intervalWitness u hu1 with ⟨x, hx, hux⟩
  Hint (strict := true) "得られた {x} に上界の条件を適用します。{u} を超えるという性質と両立しますか。"
  Hint (hidden := true) (strict := true) "入力例　`have hle : {x} ≤ {u} := {hu} {x} {hx}`"
  have hle : x ≤ u := hu x hx
  Hint "二つの不等式は矛盾します。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith

NewTheorem lt_of_not_ge TextII.intervalWitness

Conclusion "
### 紙の証明
区間の各点は 1 未満なので、1 は上界です。上界 u が 1 未満なら、第29問より u を超える区間内の点が存在し、上界の条件に反します。したがって `1 ≤ u` です。この不等式を示す背理法で排中律を使いました。
"
