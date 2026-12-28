import Game.Levels.Implications.L01_VacuousImplication
import Game.Levels.Implications.L02_FalseConclusion
import Game.Levels.Implications.L03_ImpAsOr
import Game.Levels.Implications.L04_NegImp
import Game.Levels.Implications.L05_ContraIff
import Game.Levels.Implications.L06_FalseConverse
import Game.Levels.Implications.L07_EvenOfFour
import Game.Levels.Implications.L08_IffMp
import Game.Levels.Implications.L09_IffMpr
import Game.Levels.Implications.L10_IffAnd
import Game.Levels.Implications.L11_ApplyContra
import Game.Levels.Implications.L12_SquareContra
import Game.Levels.Implications.L13_EvenOfSquare
import Game.Levels.Implications.L14_FourDvdSquare
import Game.Levels.Implications.L15_NotNecessary
import Game.Levels.Implications.L16_EvenIffFourSquare
import Game.Levels.Implications.L17_FalseInverse

World "Implications"
Title "第3回　含意と同値"
Introduction "
「4 で割り切れるならば偶数である」が真なら、結論の「偶数である」もそれだけで言えるでしょうか。

第1・2問では 3 を例に、含意全体とその結論の真偽を比べます。`P → Q` が偽になる行を真理値表で探し、逆・裏・対偶と、含意そのものの否定を区別しましょう。

同値 `P ↔ Q` からはどちら向きの含意も取り出せます。整数とその平方の偶奇を題材に、どちらを仮定してどちらを示すのか考えます。

第2・3・14〜17問には、クリア後に紙で考える課題があります。[第3回の解説](https://github.com/secondcart/TextII/blob/main/docs/world03.md) で「紙の課題の解答例を開く」を押すと確認できます。
"
Conclusion "
### 含意の真偽と反例

第1・2問の 3 は 4 で割り切れず、偶数でもありません。「4 で割り切れるならば偶数」という含意が真でも、結論を取り出すには前提の証明が必要です。含意を否定する反例には、前提が真で結論が偽の例を選びます。

### 条件の向き

`P → Q` では P は Q の十分条件、Q は P の必要条件です。`h : P ↔ Q` があれば `h.mp` で P から Q へ、`h.mpr` で Q から P へ進めます。古典論理では元の含意と対偶が同値で、逆と裏も同値です。

### 排中律を使う向き

第3問では含意から選言を導くときに `by_cases` を使い、第4問ではその結果と二重否定の除去を使いました。第5問で含意から対偶を導く向きは直接示せます。対偶から元の含意に戻る向きでは `by_contra` で排中律を使いました。

次の第4回「量化記号」では、条件を満たすものを選ぶ順序に注目します。
"
