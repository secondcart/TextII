import Game.Topics.SetOperations
open scoped Classical

World "SetOperations"
Level 13
Title "相対補集合のDe Morgan：共通部分の否定"

Introduction "
De Morgan の法則の第二式。順方向は一般の所属命題の真偽で場合分けするため古典論理を使います。

この問題ではあらかじめ古典論理による場合分けを使えるようにしています。
"

/-- 相対補集合のDe Morgan：共通部分の否定。 -/
Statement {α : Type*} (U A B : Set α) : U \ (A ∩ B) = (U \ A) ∪ (U \ B) := by
  Hint (strict := true) "U の中で共通部分に入らない元が、右辺の和集合にちょうど入るかを比べます。"
  Hint (hidden := true) (strict := true) "入力例　`ext x`"
  ext x
  Hint (strict := true) "共通部分には「かつ」、和集合には「または」を使って、差集合の条件を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]`"
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]
  Hint (strict := true) "共通部分から外れる理由を探す向きと、そこから共通部分に入れないと示す向きに分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "まず U に属し、A と B の共通部分に属さないと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "わかっている U への所属と、同時に属することの否定を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨hu, hn⟩`"
  rcases h with ⟨hu, hn⟩
  Hint (strict := true) "どちらの差集合を選ぶか決めるため、元が A に入るか調べます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases ha : {x} ∈ {A}`"
  by_cases ha : x ∈ A
  Hint (strict := true) "A に入る場合、共通部分から外れるには B に入らないはずです。右の差集合を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`right`"
  right
  Hint (strict := true) "U への所属は使えます。B に属さないことだけを残します。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{hu}, ?_⟩`"
  refine ⟨hu, ?_⟩
  Hint (strict := true) "B にも入ると仮定すれば、二つの所属がそろいます。"
  Hint (hidden := true) (strict := true) "入力例　`intro hb`"
  intro hb
  Hint (strict := true) "A と B の両方への所属を組にすると、共通部分への非所属と矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hn} ⟨{ha}, {hb}⟩`"
  exact hn ⟨ha, hb⟩
  Hint (strict := true) "A に入らない場合は、左の差集合を選べます。"
  Hint (hidden := true) (strict := true) "入力例　`left`"
  left
  Hint (strict := true) "U への所属と今得た A への非所属を組にします。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{hu}, {ha}⟩`"
  exact ⟨hu, ha⟩
  Hint (strict := true) "逆に、少なくとも一方の差集合に属していると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "どちらに属するかで分け、それぞれ U への所属と一つの非所属を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨hu, hna⟩ | ⟨hu, hnb⟩`"
  rcases h with ⟨hu, hna⟩ | ⟨hu, hnb⟩
  Hint (strict := true) "最初の枝では U への所属を先に示し、共通部分から外れることを残します。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{hu}, ?_⟩`"
  refine ⟨hu, ?_⟩
  Hint (strict := true) "共通部分に属すると仮定して、A への所属を取り出せるようにします。"
  Hint (hidden := true) (strict := true) "入力例　`intro hab`"
  intro hab
  Hint (strict := true) "二つの所属のうち最初のものが、A への非所属と矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hna} {hab}.1`"
  exact hna hab.1
  Hint (strict := true) "次の枝でも U への所属は分かっています。今度は B への非所属を使います。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{hu}, ?_⟩`"
  refine ⟨hu, ?_⟩
  Hint (strict := true) "共通部分に入るなら B にも入るはずです。共通部分への所属を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hab`"
  intro hab
  Hint (strict := true) "今度は二番目の所属が B への非所属に反します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hnb} {hab}.2`"
  exact hnb hab.2

NewTheorem TextII.relativeDeMorganUnion

Conclusion "
### 紙の証明
U の元が A と B の両方に属することを否定すると、少なくとも一方に属しません。これで右辺のいずれかに属します。逆に一方に属さなければ、両方に属することはできません。
"
