import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 19
Title "置換で恒等対応の値全体を作る"

Introduction "
第18問で出力が一つに決まると分かりました。その値を集めると、元の `A` との間にどのような関係が生まれますか。

`TextII.ReplacementFor E F` は関係 `F` 一つに対する置換の仮定です。今回は `F x y` を `y = x` とします。
"

/-- 置換で恒等対応の値全体を作る。 -/
Statement {U : Type*} (E : U → U → Prop) (hRep : TextII.ReplacementFor E (fun x y => y = x)) (A : U) : ∃ B : U, ∀ y : U, E y B ↔ E y A := by
  Hint (strict := true) "第18問の結果は、`{hRep}` が求める入力ごとの一意存在です。まずそれに名前を付けます。"
  Hint (hidden := true) (strict := true) "入力例　`have h : ∀ x : {U}, {E} x {A} → ∃! y : {U}, y = x := TextII.identityUniqueOn {E} {A}`"
  have h : ∀ x : U, E x A → ∃! y : U, y = x := TextII.identityUniqueOn E A
  Hint (strict := true) "置換に範囲と `{h}` を渡し、値全体とその所属条件を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hRep} {A} {h} with ⟨B, hB⟩`"
  rcases hRep A h with ⟨B, hB⟩
  Hint "値全体 `{B}` を候補とします。"
  Hint (hidden := true) "入力例　`refine ⟨{B}, ?_⟩`"
  refine ⟨B, ?_⟩
  Hint "どの出力について比べるかを固定します。"
  Hint (hidden := true) "入力例　`intro y`"
  intro y
  Hint "値から入力へ戻る向きと、入力を値として示す向きに分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "`{y}` が値全体に属すると仮定します。"
  Hint (hidden := true) "入力例　`intro hy`"
  intro hy
  Hint (strict := true) "`{hB}` の順方向で入力とその所属、出力との等号を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases ({hB} {y}).mp {hy} with ⟨x, hx, hyx⟩`"
  rcases (hB y).mp hy with ⟨x, hx, hyx⟩
  Hint "等式 `{hyx}` で、出力についての目標を入力についての目標に直します。"
  Hint (hidden := true) "入力例　`rw [{hyx}]`"
  rw [hyx]
  Hint "入力の所属を述べていた仮定はどれですか。"
  Hint (hidden := true) "入力例　`exact {hx}`"
  exact hx
  Hint "今度は出発点 `{A}` への所属を仮定します。"
  Hint (hidden := true) "入力例　`intro hy`"
  intro hy
  Hint "出力と同じ入力を選べば、対応条件は反射律で証明できます。"
  Hint (hidden := true) "入力例　`exact ({hB} {y}).mpr ⟨{y}, {hy}, rfl⟩`"
  exact (hB y).mpr ⟨y, hy, rfl⟩

NewDefinition TextII.ReplacementFor

NewTheorem TextII.identityReplacement
DisabledTheorem TextII.identityReplacement

Conclusion "
### 証明を振り返る
値全体 `B` の元は、必ず `A` のある元に等しくなります。逆に `A` の各元は自分自身の値として `B` に現れます。ここまでで所属条件が一致し、さらに外延性を仮定すれば `B = A` とも言えます。
"
