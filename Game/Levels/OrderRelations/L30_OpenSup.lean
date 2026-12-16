import Game.Topics.OrderRelations

World "OrderRelations"
Level 30
Title "開区間 (0,1) の上限は1"

Introduction "
端点を含まない区間でも上限や下限は存在します。候補と端点の中点を取ると、より鋭い評価を探せます。

上限 1 は区間に属しません。上界の最小性を反例で確認します。
"

/-- 開区間 (0,1) の上限は1。 -/
Statement : TextII.SupIn (fun a b : ℝ => a ≤ b) (Set.Ioo 0 1) 1 := by
  Hint (strict := true) "上界性と最小性に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "区間内の任意の x を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "{x} < 1 から {x} ≤ 1 が従います。"
  Hint (hidden := true) (strict := true) "入力例　`exact le_of_lt {hx}.2`"
  exact le_of_lt hx.2
  Hint (strict := true) "任意の上界 u を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro u hu`"
  intro u hu
  Hint (strict := true) "1 ≤ {u} でないと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`by_contra h`"
  by_contra h
  Hint (strict := true) "{u} は 1 より小さくなります。途中で使う `{u} < 1` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hu1 : {u} < 1 := lt_of_not_ge {h}`"
  have hu1 : u < 1 := lt_of_not_ge h
  Hint (strict := true) "区間内に {u} より大きな点を構成します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.intervalWitness {u} {hu1} with ⟨x, hx, hux⟩`"
  rcases TextII.intervalWitness u hu1 with ⟨x, hx, hux⟩
  Hint (strict := true) "{u} が上界なら {x} は {u} 以下です。途中で使う `{x} ≤ {u}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hle : {x} ≤ {u} := {hu} {x} {hx}`"
  have hle : x ≤ u := hu x hx
  Hint (strict := true) "二つの不等式は矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`linarith`"
  linarith

NewTheorem lt_of_not_ge TextII.intervalWitness

Conclusion "
### 紙の証明
1 は区間内の任意の数以上です。もし 1 より小さい上界 u があれば、区間内の点から u が正であることが分かり、u と 1 の中点は区間内で u より大きくなります。よって上限は 1 です。
"
