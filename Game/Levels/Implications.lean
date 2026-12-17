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
### 第3回　含意と同値
`P → Q` が偽になるのは、前提 `P` が真で結論 `Q` が偽のときだけです。含意が真だと分かっているとき、結論も真だといえるでしょうか。

- 第1〜4問では、偽の前提を持つ含意、含意と選言の関係、含意の否定を調べます。
- 第5〜7問では、対偶と逆を区別し、必要条件と十分条件を読み分けます。
- 第8〜11問では、`.mp` と `.mpr` で同値から必要な向きの含意を取り出します。
- 第12〜16問では、整数とその平方の偶奇や、4 で割り切れる条件を調べます。
- 第17問では、含意の裏と否定を反例で区別します。

第2・3・14〜17問のまとめには、紙で考える課題があります。先に自分で書いてから、[第3回の解説](https://github.com/secondcart/TextII/blob/main/docs/world03.md) で「紙の課題の解答例を開く」を押して確認しましょう。
"
Conclusion "
`P → Q` では、`P` は `Q` の十分条件、`Q` は `P` の必要条件です。古典論理では、元の含意と対偶が同値で、逆と裏も同値です。含意の否定は、前提が真で結論が偽という反例の条件を表します。

次に学べるのは第4回「量化記号」です。
"
