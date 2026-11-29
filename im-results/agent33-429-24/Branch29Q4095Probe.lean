import BB429InverseKernel

/-!
Exploratory probe only: test whether the source-rooted inverse kernel
already excludes the q = 4095 (mod 4096) branch-29 cylinder at small
certificate depths. No theorem is claimed by this file.
-/

namespace BB429Branch29Q4095Probe

def base : BB429Kernel.Affine :=
  ⟨0,32*4095+29,0,64*4095+55⟩

def shifted : BB429Kernel.Affine :=
  ⟨131072,32*(4096+4095)+29,262144,64*(4096+4095)+55⟩

#eval BB429Kernel.cert 12 base
#eval BB429Kernel.cert 16 base
#eval BB429Kernel.cert 20 base
#eval BB429Kernel.cert 24 base
#eval BB429Kernel.cert 32 base

#eval BB429Kernel.cert 12 shifted
#eval BB429Kernel.cert 16 shifted
#eval BB429Kernel.cert 20 shifted
#eval BB429Kernel.cert 24 shifted
#eval BB429Kernel.cert 32 shifted

end BB429Branch29Q4095Probe
