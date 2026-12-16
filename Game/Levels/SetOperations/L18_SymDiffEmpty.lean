import Game.Topics.SetOperations
open scoped Classical

World "SetOperations"
Level 18
Title "対称差が空集合であるための必要十分条件"

Introduction "
対称差が空なら、A だけに属する元も B だけに属する元もありません。順方向では背理法で所属を示し、逆方向では等しい集合の差が空であることを示します。選言の証明 h に対して `h.elim` に二つの枝の処理を順に渡せます。どちらの枝も所属とその否定の組 p なので、`p.2 p.1` で矛盾が出ます。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。
"

/-- 対称差が空集合であるための必要十分条件。 -/
Statement {α : Type*} (A B : Set α) : TextII.symDiffLocal A B = ∅ ↔ A = B := by
  Hint (strict := true) "一方だけに入る元がいなければ集合が等しいことと、等しいとき対称差が空になることを分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "対称差には一つも元がないと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "集合の等号を示すため、任意の元で A と B への所属を比較します。"
  Hint (hidden := true) (strict := true) "入力例　`ext x`"
  ext x
  Hint (strict := true) "まず A から B へ、次に B から A へ所属を移します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "A に入る元を考えます。"
  Hint (hidden := true) (strict := true) "入力例　`intro ha`"
  intro ha
  Hint (strict := true) "この元が B に入らないと仮定すると、一方だけに入ることになります。"
  Hint (hidden := true) (strict := true) "入力例　`by_contra hnb`"
  by_contra hnb
  Hint (strict := true) "A に入り B に入らないので、対称差の左側から所属を示しておきます。"
  Hint (hidden := true) (strict := true) "入力例　`have hx : {x} ∈ TextII.symDiffLocal {A} {B} := Or.inl ⟨{ha}, {hnb}⟩`"
  have hx : x ∈ TextII.symDiffLocal A B := Or.inl ⟨ha, hnb⟩
  Hint (strict := true) "対称差は空という仮定を使って、いま得た所属の行き先を書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{h}] at {hx}`"
  rw [h] at hx
  Hint (strict := true) "空集合に属することは不可能です。この所属が矛盾を与えます。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hx}`"
  exact hx
  Hint (strict := true) "逆方向です。今度は B に入る元から始めます。"
  Hint (hidden := true) (strict := true) "入力例　`intro hb`"
  intro hb
  Hint (strict := true) "A に入らないと仮定すれば、B だけに属する元になります。"
  Hint (hidden := true) (strict := true) "入力例　`by_contra hna`"
  by_contra hna
  Hint (strict := true) "今度は対称差の右側の条件が成り立ちます。この元が対称差に入ることを記録します。"
  Hint (hidden := true) (strict := true) "入力例　`have hx : {x} ∈ TextII.symDiffLocal {A} {B} := Or.inr ⟨{hb}, {hna}⟩`"
  have hx : x ∈ TextII.symDiffLocal A B := Or.inr ⟨hb, hna⟩
  Hint (strict := true) "対称差が空集合という等式を、先ほど得た所属に使いましょう。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{h}] at {hx}`"
  rw [h] at hx
  Hint (strict := true) "この場合も、空集合への所属そのものが矛盾になります。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hx}`"
  exact hx
  Hint (strict := true) "残る向きでは、A と B が等しいと仮定して対称差を調べます。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "B を等しい A で置き換えると、両側に同じ集合が現れます。"
  Hint (hidden := true) (strict := true) "入力例　`subst {B}`"
  subst B
  Hint (strict := true) "対称差と空集合のどちらにも元がないことを、元ごとに比べます。"
  Hint (hidden := true) (strict := true) "入力例　`ext x`"
  ext x
  Hint (strict := true) "対称差から空集合に移す向きと、空集合を出発点とする向きを分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "同じ集合どうしの対称差に入ったと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hx`"
  intro hx
  Hint (strict := true) "どちらの枝でも一つの組に A への所属とその否定があります。各枝の第二成分に第一成分を渡せば矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hx}.elim (fun h => h.2 h.1) (fun h => h.2 h.1)`"
  exact hx.elim (fun h => h.2 h.1) (fun h => h.2 h.1)
  Hint (strict := true) "最後は、仮に空集合に属したとします。"
  Hint (hidden := true) (strict := true) "入力例　`intro hf`"
  intro hf
  Hint (strict := true) "その所属だけで矛盾なので、対称差への所属も従います。"
  Hint (hidden := true) (strict := true) "入力例　`exact False.elim {hf}`"
  exact False.elim hf

Conclusion "
### 紙の証明
対称差が空なら、一方だけに属する元がありません。したがって両方向の包含が成り立ち、二集合は等しくなります。逆に等しい二集合で、一方だけに属する元はありません。
"
